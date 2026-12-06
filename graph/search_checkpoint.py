"""Record the pinned Lean archive search used by a supervisor index rebuild."""

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import shutil
import sqlite3
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DIRECTORY = ROOT / "metrics/search-checkpoints"
BASELINE = DIRECTORY / "4f5803f8-lean-bm25.json"
BENCHMARK = Path("metrics/lean-search-benchmark")
SCORER = Path("graph/lean_search_benchmark.py")


def load_scorer(path):
    spec = importlib.util.spec_from_file_location("pinned_benchmark", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def row_digest(rows):
    digest = hashlib.sha256()
    for row in rows:
        digest.update(json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode() + b"\n")
    return digest.hexdigest()


def capture(request):
    # Load and run the extractor and CLI from the clean, reviewed source checkout.
    sys.path.insert(0, str(Path.cwd() / "graph"))
    import search_archive

    rows = list(search_archive.file_rows({"lean"}))
    counts = {"file_count": len({row[3] for row in rows}), "passage_count": len(rows),
              "ordered_passages_sha256": row_digest(rows)}
    arguments = ["--source", "lean", "--limit", "5"]
    entry = "graph/search_archive.py"
    results = []
    for query in request["queries"]:
        raw = subprocess.check_output([sys.executable, "-B", entry, *arguments, query])
        targets = [line for line in raw.decode().splitlines() if line.startswith("lean/")]
        results.append({"query": query, "ranked_targets": targets,
                        "stdout_sha256": hashlib.sha256(raw).hexdigest()})
    retrieval = {"entrypoint": entry, "arguments": arguments, "engine": "SQLite FTS5/BM25",
                 "python_version": platform.python_version(), "sqlite_version": sqlite3.sqlite_version,
                 "embedding_model": None}
    if hasattr(search_archive, "lean_declaration_rows"):
        declarations = list(search_archive.file_rows({"lean"}, declarations=True))
        counts.update(declaration_count=len(declarations), ordered_declarations_sha256=row_digest(declarations))
        extractor = "graph/lean_declarations.py"
        retrieval.update(result_unit="named Lean declaration", declaration_extractor=extractor,
                         extractor_blob=subprocess.check_output(["git", "rev-parse", "HEAD:" + extractor], text=True).strip())
    score = None
    if "suite" in request:
        score = load_scorer(request["scorer"]).score(search_archive, rows, request["suite"])
    return counts, retrieval, results, score


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])


def git_ref(spec):
    return git("rev-parse", "--verify", spec).decode().strip()


def encoded(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


def save(path, data, check):
    contents = encoded(data)
    if path.is_file():
        if path.read_bytes() != contents:
            raise ValueError(f"existing search checkpoint differs: {path.relative_to(ROOT)}")
        return
    if check:
        raise ValueError(f"missing search checkpoint: {path.relative_to(ROOT)}")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(contents)
            tmp.flush()
            os.fchmod(tmp.fileno(), 0o644)
            os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def prior_receipt(revision, slot):
    directory = "metrics/search-checkpoints/rebuilds"
    names = git("ls-tree", "-r", "--name-only", revision, "--", directory).decode().splitlines()
    earlier = [n for n in names if n.endswith(".json") and Path(n).stem < slot.replace(":", "")]
    return json.loads(git("show", revision + ":" + max(earlier))) if earlier else None


def stored_scores(revision, entry):
    contents = git("show", revision + ":" + entry["results"])
    if hashlib.sha256(contents).hexdigest() != entry["sha256"]:
        raise ValueError("previous published benchmark scores failed their digest check")
    return json.loads(contents)


def snapshots(revision, suite_revision, prior, queries):
    with tempfile.TemporaryDirectory(prefix="pnp-lean-index-") as temporary:
        src = Path(temporary) / "source"
        subprocess.run(["git", "clone", "-c", "core.fsmonitor=false", "--shared", "--quiet", "--no-checkout",
                        "--no-tags", str(ROOT), str(src)], check=True)
        local_git = ["git", "-c", "core.fsmonitor=false", "-C", str(src)]
        subprocess.run([*local_git, "sparse-checkout", "set", "graph", "lean", "skills/researcher/scripts",
                        str(BENCHMARK)], check=True)
        def checkout(rev):
            subprocess.run([*local_git, "checkout", "--quiet", "--detach", rev], check=True)
        checkout(suite_revision)
        request = {"queries": queries}
        meta = {}
        if (src / BENCHMARK / "suite.json").is_file():
            scorer = Path(temporary) / "scorer.py"
            shutil.copyfile(src / SCORER, scorer)
            request.update(scorer=str(scorer), suite=load_scorer(scorer).load_suite(src / BENCHMARK))
            meta = {"suite_tree": git_ref(f"{suite_revision}:{BENCHMARK}"),
                    "scorer_blob": git_ref(f"{suite_revision}:{SCORER}")}
        def run(rev):
            checkout(rev)
            counts, retrieval, controls, scores = json.loads(subprocess.check_output(
                [sys.executable, "-B", __file__, "--capture"], input=json.dumps(request).encode(), cwd=src))
            if scores is not None:
                score_retrieval = retrieval
                if "ordered_declarations_sha256" in counts:
                    if scores.get("obligation_result_unit") == retrieval["result_unit"]:
                        scores["ordered_declarations_sha256"] = counts["ordered_declarations_sha256"]
                    else:
                        # An explicitly pinned pre-declaration scorer still evaluates the file view.
                        score_retrieval = {**retrieval, "result_unit": "best passage per Lean file",
                                           "arguments": [*retrieval["arguments"], "--group-by-file"]}
                scores = {**meta, "lean_tree": git_ref(rev + ":lean"), "corpus_digest": counts["ordered_passages_sha256"],
                          "search_blob": git_ref(f"{rev}:{retrieval['entrypoint']}"), "retrieval": score_retrieval, **scores}
            return counts, retrieval, controls, scores
        current = run(revision)
        old = None
        basis = None
        if prior and meta:
            previous = prior.get("accuracy", {})
            if all(previous.get(k) == v for k,v in meta.items()):
                old = stored_scores(revision, previous)
                basis = "published"
            else:
                old = current[3] if prior["reviewed_commit"] == revision else run(prior["reviewed_commit"])[3]
                basis = "rescored_with_same_suite"
        delta = load_scorer(request["scorer"]).changes(old, current[3]) if old else None
        return current, old, delta, basis


def report_ref(scores, check, write):
    digest = hashlib.sha256(encoded(scores)).hexdigest()
    path = DIRECTORY / "evaluations" / (digest + ".json")
    if write:
        save(path, scores, check)
    return {"results": str(path.relative_to(ROOT)), "sha256": digest}


def accuracy_entry(scores, previous, previous_revision, delta, basis, check=False, write=True):
    entry = {"suite_tree": scores["suite_tree"], "scorer_blob": scores["scorer_blob"],
             **report_ref(scores, check, write), "summary": scores["summary"]}
    if previous:
        entry["comparison"] = {"reviewed_commit": previous_revision, "basis": basis,
                               **report_ref(previous, check, write), "changes": delta}
    return entry


def rebuild(through, slot, check):
    moment = datetime.fromisoformat(slot.replace("Z", "+00:00"))
    if moment.utcoffset() is None:
        raise ValueError("supply the supervisor slot with its UTC offset")
    slot = moment.astimezone(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
    revision = git_ref(through + "^{commit}")
    baseline = json.loads(BASELINE.read_bytes())
    queries = [item["query"] for item in baseline["queries"]]
    prior = prior_receipt(revision, slot)
    (counts, retrieval, results, scores), old, delta, basis = snapshots(revision, revision, prior, queries)
    source = {**baseline["source"], **counts, "commit": revision, "lean_git_tree": git_ref(revision + ":lean")}
    search_blob = git_ref(revision + ":" + retrieval["entrypoint"])
    for path in sorted(DIRECTORY.glob("*-lean-bm25.json")):
        previous = json.loads(path.read_bytes())
        prev = previous["source"]["commit"]
        if ({**previous["source"], "commit": revision} == source and previous["retrieval"] == retrieval
                and previous["queries"] == results and git_ref(prev + ":" + retrieval["entrypoint"]) == search_blob):
            break
    else:
        manifest = {"format_version": 1, "scope": "Supervisor local Lean-only lexical search",
                    "recorded_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
                    "source": source, "retrieval": retrieval, "queries": results}
        fingerprint = hashlib.sha256(json.dumps([source, search_blob, retrieval, results],
                                                sort_keys=True).encode()).hexdigest()
        path = DIRECTORY / (fingerprint + "-lean-bm25.json")
        save(path, manifest, check)
    receipt = {"scheduled_utc": slot, "reviewed_commit": revision, "manifest": str(path.relative_to(ROOT)),
               "manifest_sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
    if scores:
        receipt["accuracy"] = accuracy_entry(scores, old, prior["reviewed_commit"] if prior else None, delta, basis, check)
    log = DIRECTORY / "rebuilds" / (slot.replace(":", "") + ".json")
    save(log, receipt, check)
    return log.relative_to(ROOT)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--replay", metavar="COMMIT", help="evaluate this historical corpus without claiming an audit slot")
    parser.add_argument("--previous", metavar="COMMIT", help="compare a second historical corpus with the same suite")
    parser.add_argument("--suite-revision", default="HEAD", help="published benchmark and scorer revision for replay")
    parser.add_argument("--save-scores", action="store_true", help="write content-addressed score files for a historical replay")
    args = parser.parse_args()
    if args.capture:
        print(json.dumps(capture(json.load(sys.stdin))))
    elif args.replay:
        rev = git_ref(args.replay + "^{commit}")
        prior = {"reviewed_commit":git_ref(args.previous + "^{commit}")} if args.previous else None
        suite_rev = git_ref(args.suite_revision + "^{commit}")
        qs = [item["query"] for item in json.loads(BASELINE.read_bytes())["queries"]]
        current, old, delta, basis = snapshots(rev, suite_rev, prior, qs)
        if current[3] is None:
            parser.error("the chosen suite revision predates the benchmark")
        print(json.dumps({"reviewed_commit":rev, "suite_revision":suite_rev, **accuracy_entry(
            current[3], old, prior["reviewed_commit"] if prior else None, delta, basis, write=args.save_scores)}, indent=2))
    else:
        parser.error("supply --replay COMMIT")
