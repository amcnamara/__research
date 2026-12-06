"""Replay the Lean research search benchmark and prepare captures and human review forms."""

import argparse
from collections import Counter
from contextlib import closing
from datetime import datetime, timezone
import hashlib
import json
from itertools import islice
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


DIR = Path("metrics/lean-search-benchmark")
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
KINDS = ("ticket", "paraphrase", "lean_state", "cross_family", "missing_premise")
SCOPES = ("local_lean", "project_archive", "published")
DECLARATION = re.compile(
    r"^\s*(?:/--.*?-/\s*)?(?:@\[.*?\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|inductive|structure|class|instance|axiom|opaque)\b"
)


def query_digest(case):
    fields = [case[k] for k in ("id", "family", "scope", "kind", "query")]
    return hashlib.sha256(json.dumps(fields, ensure_ascii=False).encode()).hexdigest()


def source_ref(item):
    path, n = item["target"].rsplit(":", 1)
    if not path.startswith("lean/") or ".." in Path(path).parts or not path.endswith(".lean") or int(n) < 1:
        raise ValueError(f"invalid Lean reference {item['target']}")
    if not re.fullmatch(r"[0-9a-f]{40}", item["blob"]):
        raise ValueError(f"invalid Git blob for {item['target']}")
    return path, int(n)


def check_judged_line(directory, tree, label):
    path, line = source_ref(label)
    git = ["git", "-C", str(directory)]
    blob = subprocess.check_output([*git, "rev-parse", "--verify", f"{tree}:{path[5:]}"], text=True).strip()
    if blob != label["blob"]:
        raise ValueError(f"judged source was not present in the reviewed Lean tree: {label['target']}")
    lines = subprocess.check_output([*git, "cat-file", "blob", blob], text=True).splitlines()
    if line > len(lines) or not DECLARATION.match(lines[line-1]):
        raise ValueError(f"expected a declaration header at {label['target']}")
    return path


def load_suite(directory):
    suite = json.loads((directory / "suite.json").read_text())
    if suite["version"] != 1 or len(suite["file_lookups"]) != 86:
        raise ValueError("expected version 1 and its 86 frozen note titles")
    if set(suite["families"].values()) != {"development", "holdout"}:
        raise ValueError("invalid family split")
    cases = [json.loads(s) for s in (directory / "obligations.jsonl").read_text().splitlines() if s.strip()]
    cases.extend(json.loads(p.read_text()) for p in sorted((directory / "captures").glob("*.json")))
    by_id = {}
    lead_splits = {}
    for case in cases:
        key = case["id"]
        if not SLUG.fullmatch(key) or key in by_id or not case["query"].strip():
            raise ValueError(f"invalid or duplicate obligation {key}")
        if case["family"] not in suite["families"] or case["kind"] not in KINDS or case["scope"] not in SCOPES:
            raise ValueError(f"unknown family, query kind or scope for {key}")
        split = suite["families"][case["family"]]
        if any(suite["families"].get(f) != split for f in case.get("related_families", [])):
            raise ValueError(f"related theorem families cross the tuning split for {key}")
        for lead in case.get("leads", []):
            if lead.startswith("lean/") and lead_splits.setdefault(lead.split(":")[0], split) != split:
                raise ValueError(f"the same Lean source crosses the tuning split for {key}")
        by_id[key] = case
    reviews = {}
    for path in sorted((directory / "judgments").glob("*.json")):
        key = path.stem
        review = json.loads(path.read_text())
        if key not in by_id or review["id"] != key or review["query_sha256"] != query_digest(by_id[key]):
            raise ValueError(f"judgment does not match the frozen question in {path}")
        if not all(review[f].strip() for f in ("reviewer", "evidence")) or type(review["answerable"]) is not bool:
            raise ValueError(f"human reviewer, evidence and answerability required in {path}")
        if review["answerable"] != bool(review["direct"]):
            raise ValueError(f"direct-use labels disagree with answerability in {path}")
        local = by_id[key]["scope"] == "local_lean"
        if local and not re.fullmatch(r"[0-9a-f]{40}", review["reviewed_lean_tree"]):
            raise ValueError(f"pin the corpus assessed in {path}")
        seen = set()
        for label in review["direct"] + review["near_misses"]:
            if local:
                source = check_judged_line(directory, review["reviewed_lean_tree"], label)
                split = suite["families"][by_id[key]["family"]]
                if suite["families"].get(label.get("family")) != split:
                    raise ValueError(f"assign the judged theorem to a family in the same split for {key}")
                if lead_splits.setdefault(source, split) != split:
                    raise ValueError(f"judged source crosses the tuning split for {key}")
            elif not label.get("revision", "").strip():
                raise ValueError(f"pin the project or published result in {path}")
            if not label["reason"].strip() or label["target"] in seen:
                raise ValueError(f"missing reason or conflicting judgments in {path}")
            seen.add(label["target"])
        reviews[key] = review
    return {**suite, "cases": by_id, "reviews": reviews}


def attached_doc_start(lines, declaration):
    """Return the first line of the declaration's /-- doc comment, or its header."""
    end = declaration - 2
    while end >= 0 and (not lines[end].strip() or re.fullmatch(r"\s*@\[.*\]\s*", lines[end])):
        end -= 1
    if end < 0 or not lines[end].rstrip().endswith("-/"):
        return declaration
    depth = 0
    for index in range(end, -1, -1):
        line = lines[index]
        for token in reversed(list(re.finditer(r"/-|-/", line))):
            depth += 1 if token.group() == "-/" else -1
            if depth == 0:
                offset = token.start()
                if not line[:offset].strip() and line.startswith("/--", offset):
                    return index + 1
                return declaration
    return declaration


def passage_ranks(targets, labels, spans, sources):
    positions = []
    for item in labels:
        path, line = source_ref(item)
        if path not in sources:
            sources[path] = Path(path).read_text().splitlines()
        first = attached_doc_start(sources[path], line)
        for rank, target in enumerate(targets, 1):
            hit_path, start, end = spans[target]
            if hit_path == path and start <= line and end >= first:
                positions.append(rank)
    return min(positions, default=None)


def rankings(archive, rows, cases, lookups, declarations):
    if not hasattr(archive, "ranked_hits"):
        # Historical corpora had a single-query CLI and a separate file-level scorer.
        def cli(query, limit):
            if not any(word not in archive.STOP_WORDS for word in re.findall(r"[^\W_]+", query.casefold())):
                return []
            raw = subprocess.check_output([sys.executable, "-B", "graph/search_archive.py",
                                           "--source", "lean", "--limit", str(limit), "--", query], text=True)
            return [line for line in raw.splitlines() if line.startswith("lean/")]
        if Path("graph/evaluate_lean_taxonomy.py").is_file():
            from evaluate_lean_taxonomy import ranks
            file_ranks = ranks(rows, lookups, {})
        else:
            size = len({row[3] for row in rows})
            file_ranks = {}
            for query, cited in lookups.items():
                files = (target.rsplit(":", 1)[0] for target in cli(query, max(1, size)))
                file_ranks[query] = next((n for n, f in enumerate(files, 1) if f in cited), None)
        return file_ranks, {key: cli(case["query"], 5) for key, case in cases}
    with closing(archive.create_index()) as db:
        db.executemany("INSERT INTO docs VALUES (?, ?, ?, ?, ?)", rows)
        def hits(text):
            query = archive.query_expression(text)
            return archive.ranked_hits(db, query) if query else ()
        file_ranks = {}
        for query, cited in lookups.items():
            file_ranks[query] = next((n for n, hit in enumerate(hits(query), 1) if hit[1] in cited), None)
        if declarations is not None:
            db.execute("DELETE FROM docs")
            db.executemany("INSERT INTO docs VALUES (?, ?, ?, ?, ?)", declarations)
        targets = {key: [h[0] for h in islice(hits(case["query"]), 5)] for key, case in cases}
        return file_ranks, targets


def score(archive, rows, suite):
    spans = {}
    sources = {}
    declarations = None
    if hasattr(archive, "lean_declaration_rows"):
        declarations = [record for path in dict.fromkeys(row[3] for row in rows)
                        for record in archive.lean_declaration_rows(Path(path), path)]
    else:
        for _, passage, target, path, _ in rows:
            line = int(target.rsplit(":", 1)[1])
            spans[target] = (path, line, line + passage.count("\n"))
    def label_rank(top, labels):
        if declarations is None:
            return passage_ranks(top, labels, spans, sources)
        accepted = {label["target"] for label in labels}
        return next((rank for rank, target in enumerate(top, 1) if target in accepted), None)
    tree = subprocess.check_output(["git", "ls-tree", "-rz", "HEAD", "--", "lean"])
    blobs = {}
    lean_tree = subprocess.check_output(["git", "rev-parse", "HEAD:lean"], text=True).strip()
    for entry in tree.decode().split("\0"):
        if entry:
            header, path = entry.split("\t", 1)
            blobs[path] = header.split()[2]
    cases = suite["cases"]
    eligible = [(key, case) for key, case in cases.items() if case["scope"] == "local_lean"]
    lookup, targets = rankings(archive, rows, eligible, suite["file_lookups"], declarations)
    outcomes = {}
    for key, case in cases.items():
        result = {"split": suite["families"][case["family"]], "scope": case["scope"], "query_sha256": query_digest(case)}
        outcomes[key] = result
        if key not in targets:
            result["status"] = "outside_index"
            result["archive_leads"] = case.get("leads", [])
            if "archived_disposition" in case:
                result["archived_disposition"] = case["archived_disposition"]
            continue
        top = targets[key]
        result.update(status="awaiting_review", top5=top)
        if case.get("provenance", {}).get("type") == "ticket_issued":
            leads = {lead.split(":")[0] for lead in case["leads"] if lead.startswith("lean/")}
            rank = next((n for n, target in enumerate(top, 1) if target.rsplit(":", 1)[0] in leads), None)
            result["handoff_file"] = {"available": bool(leads.intersection(blobs)), "rank": rank}
        control = case.get("control")
        if control:
            path, _ = source_ref(control)
            result["control"] = {"relation": control["relation"], "available": blobs.get(path) == control["blob"],
                                 "rank": label_rank(top, [control]) if blobs.get(path) == control["blob"] else None}
        review = suite["reviews"].get(key)
        if review:
            labels = review["direct"] + review["near_misses"]
            if ((not review["answerable"] and lean_tree != review["reviewed_lean_tree"])
                    or any(blobs.get(source_ref(label)[0]) != label["blob"] for label in labels)):
                result["status"] = "source_changed"
                continue
            result.update(status="answerable" if review["answerable"] else "no_known_answer",
                          first_usable=label_rank(top, review["direct"]),
                          first_known_near_miss=label_rank(top, review["near_misses"]))
    def summary(values):
        values = list(values)
        statuses = Counter(v["status"] for v in values)
        hits = sum(v.get("first_usable") is not None for v in values)
        return {"queries": len(values), "statuses": dict(sorted(statuses.items())), "usable_top5": hits,
                "answerable": statuses["answerable"], "usable_top5_rate": hits/statuses["answerable"] if statuses["answerable"] else None,
                "known_near_misses_top5": sum(v.get("first_known_near_miss") is not None for v in values)}
    controls = [v["control"] for v in outcomes.values() if "control" in v]
    handoffs = [v["handoff_file"] for v in outcomes.values() if "handoff_file" in v]
    unit = {"obligation_result_unit": "named Lean declaration"} if declarations is not None else {}
    return {**unit, "file_ranks": lookup, "obligations": outcomes, "summary": {
        "file_lookups": len(lookup), "cited_file_top5": sum(r is not None and r <= 5 for r in lookup.values()),
        "archived_ticket_files": {"queries": len(handoffs), "available": sum(h["available"] for h in handoffs),
                                 "found_top5": sum(h["rank"] is not None for h in handoffs)},
        "reference_controls": {relation: {"available":sum(c["available"] for c in controls if c["relation"] == relation),
                                         "surfaced_top5":sum(c["rank"] is not None for c in controls if c["relation"] == relation)}
                               for relation in ("direct", "near_miss")},
        "human": summary(outcomes.values()), "by_split": {s: summary(v for v in outcomes.values() if v["split"] == s)
                                                         for s in ("development", "holdout")},
        "false_direct_use_recommendations": None, "retriever_output": "ranked_candidates_only"}}


def changes(old, new):
    def paired(before, after):
        moves = {key: [before[key], after[key]] for key in sorted(before.keys() & after.keys())
                 if before[key] != after[key]}
        passed = lambda r: r is not None and r <= 5
        return {"gained": [k for k,(a,b) in moves.items() if not passed(a) and passed(b)],
                "lost": [k for k,(a,b) in moves.items() if passed(a) and not passed(b)],
                "rank_changes": moves}
    def reviewed(result):
        return {k:v["first_usable"] for k,v in result["obligations"].items() if v["status"] == "answerable"}
    before = old["obligations"]
    after = new["obligations"]
    controls = {}
    for relation in ("direct", "near_miss"):
        def available(items):
            return {k: v["control"]["rank"] for k, v in items.items() if v.get("control", {}).get("available")
                    and v["control"]["relation"] == relation}
        a, b = available(before), available(after)
        controls[relation] = {**paired(a, b), "newly_available": sorted(b.keys() - a.keys()),
                              "no_longer_available": sorted(a.keys() - b.keys())}
    def handoff_ranks(items):
        return {k: v["handoff_file"]["rank"] for k, v in items.items() if v.get("handoff_file", {}).get("available")}
    prior_files, current_files = handoff_ranks(before), handoff_ranks(after)
    return {"file_lookups": paired(old["file_ranks"], new["file_ranks"]), "reference_controls": controls,
            "archived_ticket_files": {**paired(prior_files, current_files),
                                     "newly_available": sorted(current_files.keys() - prior_files.keys()),
                                     "no_longer_available": sorted(prior_files.keys() - current_files.keys())},
            "human_answerable": paired(reviewed(old), reviewed(new)),
            "human_known_near_misses": paired({k:v["first_known_near_miss"] for k,v in before.items() if "first_known_near_miss" in v},
                                             {k:v["first_known_near_miss"] for k,v in after.items() if "first_known_near_miss" in v}),
            "status_changes": {k:[before[k]["status"], v["status"]] for k,v in after.items()
                               if k in before and before[k]["status"] != v["status"]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("tuning-data", help="export only human-labeled local development examples")
    forms = sub.add_parser("review-form", help="print a review packet with the frozen question and its source leads")
    forms.add_argument("id", nargs="?")
    forms.add_argument("--split", choices=("development", "holdout"))
    forms.add_argument("--scores", type=Path, help="include the actual top five from a published score file")
    capture = sub.add_parser("capture", help="record the exact query from stdin before searching")
    capture.add_argument("id")
    capture.add_argument("--family", required=True)
    capture.add_argument("--kind", choices=KINDS, required=True)
    capture.add_argument("--scope", choices=SCOPES, default="local_lean")
    capture.add_argument("--source", required=True, help="ticket, proof state or iteration that raised the question")
    capture.add_argument("--search", action="store_true", help="run the archive query after the capture is durable")
    args = parser.parse_args()
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    directory = root / DIR
    suite = load_suite(directory)
    if args.action == "tuning-data":
        examples = []
        for key, review in suite["reviews"].items():
            case = suite["cases"][key]
            if case["scope"] == "local_lean" and suite["families"][case["family"]] == "development":
                examples.append({"id": key, "family": case["family"], "query": case["query"],
                                 "direct": review["direct"], "near_misses": review["near_misses"]})
        print(json.dumps(examples, ensure_ascii=False, indent=2))
        return
    if args.action == "capture":
        key = args.id
        if not SLUG.fullmatch(key) or key in suite["cases"] or args.family not in suite["families"]:
            parser.error("supply a new lowercase slug and a family listed in suite.json")
        query = sys.stdin.read().removesuffix("\n")
        if not query.strip() or not args.source.strip():
            parser.error("supply the original query on stdin and its source")
        if args.search and args.scope == "published":
            parser.error("capture first, then use the specified published source for the search")
        case = dict(id=key, family=args.family, kind=args.kind, scope=args.scope, query=query, provenance={
            "type":"captured_before_search", "source":args.source,
            "captured_at":datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "head":subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()})
        path = directory / "captures" / (key + ".json")
        path.parent.mkdir(parents=True, exist_ok=True)
        # Publish a complete capture once; competing writers cannot replace it.
        with tempfile.NamedTemporaryFile(dir=path.parent) as tmp:
            tmp.write((json.dumps(case, ensure_ascii=False, indent=2) + "\n").encode())
            tmp.flush()
            os.fsync(tmp.fileno())
            try:
                os.link(tmp.name, path)
            except FileExistsError:
                parser.error(f"obligation {key} was already captured")
        print(path.relative_to(root), flush=True)
        if args.search:
            filters = ["--source", "lean"] if args.scope == "local_lean" else []
            subprocess.run([sys.executable, "-B", "graph/search_archive.py", *filters,
                            "--limit", "5", "--", query], cwd=root, check=True)
        return
    if args.id and args.id not in suite["cases"]:
        parser.error("unknown obligation")
    packet = []
    scores = json.loads(args.scores.read_text()) if args.scores else None
    tree = scores["lean_tree"] if scores else subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD:lean"], text=True).strip()
    for key, case in suite["cases"].items():
        split = suite["families"][case["family"]]
        if (args.id and key != args.id) or (args.split and split != args.split):
            continue
        item = {"id": key, "query_sha256":query_digest(case), "query":case["query"],
                          "family":case["family"], "split":split, "scope":case["scope"],
                          "provenance":case["provenance"], "leads":case.get("leads",[]),
                          "reviewer":"", "evidence":"", "reviewed_lean_tree":tree, "answerable":None,
                          "direct":[], "near_misses":[]}
        if "archived_disposition" in case:
            item["archived_disposition"] = case["archived_disposition"]
        if scores:
            saved = scores["obligations"].get(key)
            if not saved or saved.get("query_sha256") != item["query_sha256"]:
                parser.error(f"score file does not contain this frozen question: {key}")
            item["returned_passages"] = saved.get("top5", [])
        packet.append(item)
    if args.id and not packet:
        parser.error("obligation is outside the requested split")
    print(json.dumps(packet[0] if args.id else packet, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
