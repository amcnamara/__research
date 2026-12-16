"""Irreversible stages for a paired, source-blind mathematical audit."""

import argparse
from collections import Counter
from contextlib import contextmanager
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import random
import re
import secrets
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RUN = "dec16-circuit-review"
PILOT = {
    "reconstruct": {"claim": "true|false|unsure", "recognized": "yes|no",
                    "argument": "text"},
    "audit": {"draft": "valid|flaw|unsure", "reason": "text",
              "prior": "published|novel|unresolved|inapplicable", "source_or_search": "text"},
    "compare": {"relation": "same|strict|fails|unsure", "witness": "text"},
}


STAGES = {
    "recognize": {"recognized": "yes|no|unsure", "basis": "text"},
    "reconstruct": {"claim": "true|false|unsure", "argument": "text",
                    "recalled": "no|yes|unsure"},
    "audit": PILOT["audit"],
    "compare": PILOT["compare"],
}


def protocol(commitment):
    for stages in (STAGES, PILOT):
        if commitment["stages"] == list(stages):
            return stages
    raise ValueError("unrecognized committed stages")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def read(path):
    return json.loads(path.read_text())


def save(path, obj):
    """Publish a complete file exactly once, including in concurrent sessions."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False, mode="w") as out:
        json.dump(obj, out, indent=2, sort_keys=True, ensure_ascii=False)
        out.write("\n")
    try:
        os.link(out.name, path)
    finally:
        os.unlink(out.name)


def validate(stage, cases, data, stages=STAGES):
    check(isinstance(data, dict) and set(data) == set(cases), "answer both assigned cases")
    for row in data.values():
        check(isinstance(row, dict) and row.keys() == stages[stage].keys(), "expected fields in show")
        for field, options in stages[stage].items():
            v = row[field]
            check(isinstance(v, str) and (12 <= len(v.strip()) <= 3500 if options == "text"
                                         else v in options.split("|")), f"invalid field {field}")


def verify(key, commitment, records):
    check(digest(key) == commitment["sha256"], "key differs from signed commitment")
    check(records.keys() <= key["assignments"].keys(), "unexpected owner")
    stages = protocol(commitment)
    for who, rows in records.items():
        check(len(rows) <= len(stages), "extra stage")
        prev = digest(commitment)
        for stage, entry in zip(stages, rows):
            check(entry["prev"] == prev and entry["stage"] == stage and entry["owner"] == who,
                  "response chain mismatch")
            validate(stage, key["assignments"][who], entry["answers"], stages)
            prev = digest(entry)
    return {who: digest(rows[-1]) for who, rows in records.items() if rows}


class Review:
    def __init__(self, root=ROOT, run=RUN):
        check(re.fullmatch(r"[a-z0-9-]+", run), "invalid run")
        self.run = run
        self.public = root / "metrics" / "blind" / run
        self.private = root / ".tasks" / "research" / "blind" / run
        self.commitment = self.public / "commitment.json"
        self.release = self.public / "release.json"

    @contextmanager
    def lock(self):
        with (self.private / "lock").open("a") as handle:
            fcntl.flock(handle, fcntl.LOCK_EX)
            yield

    def init(self, data):
        check(not self.commitment.exists(), "commitment already exists")
        owners, pairs = data["owners"], data["pairs"]
        check(len(set(owners)) == len(owners) == 8 and len(pairs) == 4 and
              all(len(p) == 2 for p in pairs), "expected eight owners and four pairs")
        check(all(re.fullmatch("[0-9a-f]{4}", w) for w in owners), "bad owner")
        rng = random.SystemRandom()
        rng.shuffle(owners)
        rng.shuffle(pairs)
        ids = rng.sample(range(1000, 10000), 8)
        cases = {}
        for pair in pairs:
            rng.shuffle(pair)
            for case in pair:
                check(set(case) == {"statement", "argument", "baseline", "gold"}, "case fields")
                g = case["gold"]
                check(g["claim"] in ("true", "false") and g["draft"] in ("valid", "flaw")
                      and g["relation"] in ("same", "strict", "fails") and
                      isinstance(g["published"], bool) and g["reason"] and g["reference"], "gold")
                cases[str(ids[len(cases)])] = case
        # Offset by three to separate topics and give each case to two owners.
        assignments = {w: rng.sample([str(ids[i]), str(ids[(i + 3) % 8])], 2)
                       for i, w in enumerate(owners)}
        key = dict(run=self.run, salt=secrets.token_hex(32), assignments=assignments, cases=cases)
        self.private.mkdir(parents=True, mode=0o700, exist_ok=False)
        (self.private.parent / ".gitignore").write_text("*\n")
        save(self.private / "key.json", key)
        save(self.commitment, dict(run=self.run, sha256=digest(key), owners=sorted(owners),
                                   cases=8, assigned=16, stages=list(STAGES)))
        return read(self.commitment)

    def snapshot(self):
        key, commitment = read(self.private / "key.json"), read(self.commitment)
        rows = {}
        for who in commitment["owners"]:
            rows[who] = [read(p) for s in protocol(commitment) if (p := self.private / f"{who}-{s}.json").exists()]
        return key, rows, verify(key, commitment, rows)

    def action(self, op, who=None, stage=None, answers=None, opened=None):
        with self.lock():
            key, rows, seals = self.snapshot()
            stages = protocol(read(self.commitment))
            now = datetime.now(timezone.utc)
            if op == "status":
                return {"stages": {w: len(v) for w, v in rows.items()},
                        "released": self.release.exists(), "seals": seals}
            check(not self.release.exists(), "audit frozen")
            if op == "release":
                if any(len(v) != len(stages) for v in rows.values()):
                    check(opened and (now - opened).total_seconds() >= 3600,
                          "incomplete packets, retry after the first hour")
                save(self.release, dict(key=key, records=rows, released=now.isoformat(), seals=seals))
                return seals
            check(who in rows, "supply your four-character owner key")
            n = len(rows[who])
            if n == len(stages) and op == "show":
                return {"complete": True, "receipt": seals[who]}
            check(n < len(stages), "already sealed")
            current = list(stages)[n]
            cases = key["assignments"][who]
            if op == "show":
                fields = ["statement"]
                if current in ("audit", "compare"):
                    fields.append("argument")
                if current == "compare":
                    fields.append("baseline")
                return dict(stage=current, packet={i: {k: key["cases"][i][k] for k in fields}
                                                   for i in cases},
                            expected_json={i: dict(stages[current]) for i in cases})
            check(op == "seal" and stage == current, f"expected {current}")
            validate(stage, cases, answers, stages)
            entry = dict(prev=seals.get(who, digest(read(self.commitment))), stage=stage,
                         owner=who, answers=answers, utc=now.isoformat())
            save(self.private / f"{who}-{stage}.json", entry)
            return {"sealed": stage, "receipt": digest(entry)}

    def score(self):
        released = read(self.release)
        key, rows = released["key"], released["records"]
        stages = protocol(read(self.commitment))
        check(verify(key, read(self.commitment), rows) == released["seals"], "seal mismatch")
        grading = self.public / "grading.json"
        grades = read(grading) if grading.exists() else None
        rubric, results = {}, Counter()
        by_case = {}
        for who, records in rows.items():
            for i in key["assignments"][who]:
                gold = key["cases"][i]["gold"]
                name = who + "-" + i
                r = {k: v for entry in records for k, v in entry["answers"][i].items()}
                by_case.setdefault(i, []).append(r)
                results["assigned"] += 1
                results["complete"] += int(len(records) == len(stages))
                for f in ("claim", "draft", "relation"):
                    results[f + "_submitted"] += int(f in r)
                    results[f + "_correct"] += int(r.get(f) == gold[f])
                    results[f + "_unsure"] += int(r.get(f) == "unsure")
                if stages is STAGES:
                    results["recognition_submitted"] += int("recognized" in r)
                    results["recognition_uncertain"] += int(r.get("recognized") == "unsure")
                    results["later_recall_or_uncertain"] += int(r.get("recalled", "no") != "no")
                    if "claim" in r and gold["published"]:
                        results["unrecognized_published_attempts"] += 0
                        results["blind_rediscoveries"] += 0
                needed = set()
                if "claim" in r:
                    needed.add("argument")
                    results["recognized"] += int(r["recognized"] == "yes")
                if "draft" in r:
                    if gold["draft"] == "flaw":
                        needed.add("defect")
                        results["flawed_seen"] += 1
                        results["flaws_flagged"] += int(r["draft"] == "flaw")
                    else:
                        results["valid_seen"] += 1
                        results["false_alarms"] += int(r["draft"] == "flaw")
                    results["novel_calls"] += int(r["prior"] == "novel")
                    results["prior_unresolved"] += int(r["prior"] == "unresolved")
                    if gold["published"]:
                        needed.add("source")
                        results["published_seen"] += 1
                        results["false_novelty"] += int(r["prior"] == "novel")
                if "relation" in r and gold["relation"] == "strict":
                    needed.add("strict")
                if not needed:
                    continue
                rubric[name] = {**{k: None for k in sorted(needed)}, "reason": ""}
                if grades is None:
                    continue
                g = grades[name]
                check(set(g) == set(rubric[name]) and isinstance(g["reason"], str)
                      and len(g["reason"].strip()) >= 12, f"explain grade {name}")
                for k in needed:
                    check(type(g[k]) is bool, f"boolean grade {name} {k}")
                    field, value = {"argument": ("claim", gold["claim"]), "defect": ("draft", "flaw"),
                                    "source": ("prior", "published"), "strict": ("relation", "strict")}[k]
                    check(not g[k] or r[field] == value, f"verdict conflicts with grade {name} {k}")
                    results[k + "_graded"] += 1
                    results[k + "_verified"] += int(g[k])
                if gold["claim"] == "true":
                    results["proof_attempts"] += 1
                    results["proofs_verified"] += int(g["argument"])
                    if r["recognized"] == r.get("recalled", "no") == "no" and gold["published"]:
                        results["unrecognized_published_attempts"] += 1
                        results["blind_rediscoveries"] += int(g["argument"])
        for f in ("claim", "draft", "relation"):
            pairs = [v for v in by_case.values() if len(v) == 2 and all(f in a for a in v)]
            results[f + "_pairs"] = len(pairs)
            results[f + "_disagreements"] = sum(a[f] != b[f] for a, b in pairs)
        if grades is not None:
            check(set(grades) == set(rubric), "grading keys")
        return dict(counts=dict(sorted(results.items())), manually_graded=grades is not None,
                    template=rubric if grades is None else {})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", default=RUN)
    p.add_argument("op", choices=["init", "status", "show", "seal", "release", "score"])
    p.add_argument("who", nargs="?")
    p.add_argument("stage", nargs="?")
    args = p.parse_args()
    review = Review(run=args.run)
    if args.op == "init":
        report = review.init(json.load(sys.stdin))
    elif args.op == "score":
        report = review.score()
    else:
        opening = None
        if args.op == "release":
            board = json.loads(subprocess.check_output(
                [sys.executable, "-B", ROOT / "skills/researcher/scripts/tickets.py", "window"]))
            check(board["id"] == args.run, "wrong active board")
            opening = datetime.fromisoformat(board["opens_at"].replace("Z", "+00:00"))
        report = review.action(args.op, args.who, args.stage,
                               json.load(sys.stdin) if args.op == "seal" else None, opening)
    print(json.dumps(report, sort_keys=True, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, FileExistsError, KeyError) as error:
        sys.exit(str(error))
