"""Record the pinned Lean archive search used by a supervisor index rebuild."""

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import sqlite3
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DIRECTORY = ROOT / "metrics/search-checkpoints"
BASELINE = DIRECTORY / "4f5803f8-lean-bm25.json"


def capture(queries):
    # This process runs in a clean checkout. Load its extractor and execute its search CLI.
    sys.path.insert(0, str(Path.cwd() / "graph"))
    from search_archive import file_rows

    digest = hashlib.sha256()
    paths = set()
    count = 0
    for row in file_rows({"lean"}):
        digest.update(json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode() + b"\n")
        paths.add(row[3])
        count += 1
    arguments = ["--source", "lean", "--limit", "5"]
    entry = "graph/search_archive.py"
    results = []
    for query in queries:
        raw = subprocess.check_output([sys.executable, "-B", entry, *arguments, query])
        targets = [line for line in raw.decode().splitlines() if line.startswith("lean/")]
        results.append({"query": query, "ranked_targets": targets,
                        "stdout_sha256": hashlib.sha256(raw).hexdigest()})
    return {"file_count": len(paths), "passage_count": count,
            "ordered_passages_sha256": digest.hexdigest()}, {
                "entrypoint": entry, "arguments": arguments, "engine": "SQLite FTS5/BM25",
                "python_version": platform.python_version(), "sqlite_version": sqlite3.sqlite_version,
                "embedding_model": None}, results


def git_ref(spec):
    return subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--verify", spec], text=True).strip()


def save(path, data, check):
    contents = (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()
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


def rebuild(through, slot, check):
    moment = datetime.fromisoformat(slot.replace("Z", "+00:00"))
    if moment.utcoffset() is None:
        raise ValueError("supply the supervisor slot with its UTC offset")
    slot = moment.astimezone(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
    revision = git_ref(through + "^{commit}")
    baseline = json.loads(BASELINE.read_bytes())
    queries = [item["query"] for item in baseline["queries"]]
    with tempfile.TemporaryDirectory(prefix="pnp-lean-index-") as temporary:
        src = Path(temporary) / "source"
        subprocess.run(["git", "clone", "--local", "--shared", "--quiet", "--no-checkout",
                        "--no-tags", str(ROOT), str(src)], check=True)
        git = ["git", "-c", "core.fsmonitor=false", "-C", str(src)]
        subprocess.run([*git, "sparse-checkout", "set", "graph", "lean", "skills/researcher/scripts"], check=True)
        subprocess.run([*git, "checkout", "--quiet", "--detach", revision], check=True)
        counts, retrieval, results = json.loads(subprocess.check_output(
            [sys.executable, "-B", __file__], input=json.dumps(queries).encode(), cwd=src))

    source = {**baseline["source"], **counts, "commit": revision, "lean_git_tree": git_ref(revision + ":lean")}
    search_blob = git_ref(revision + ":" + retrieval["entrypoint"])
    for path in sorted(DIRECTORY.glob("*-lean-bm25.json")):
        old = json.loads(path.read_bytes())
        prev = old["source"]["commit"]
        if ({**old["source"], "commit": revision} == source and old["retrieval"] == retrieval
                and old["queries"] == results and git_ref(prev + ":" + retrieval["entrypoint"]) == search_blob):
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
    log = DIRECTORY / "rebuilds" / (slot.replace(":", "") + ".json")
    save(log, receipt, check)
    return log.relative_to(ROOT)


if __name__ == "__main__":
    print(json.dumps(capture(json.load(sys.stdin))))
