"""Refresh the cumulative, self-contained HTML research tree at a pinned Git revision."""
import argparse
import base64
import gzip
import fcntl
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
HTML = HERE / "research-tree.html"
LEDGER = HERE / "research-tree.jsonl"
MARK = '<script type="application/json" id="research-history">'
NAV = '<script type="application/json" id="archive-navigation">'
# Include every era and directory, including files subsequently renamed or deleted.
# Publications themselves must not trigger an endless sequence of quiet-hour refreshes.
PUBLICATION_FILES = {"graph/research-tree.html", "graph/research-tree.jsonl", "graph/search_checkpoint.py",
                     "graph/update_research_tree.py", ".github/workflows/research-graph-pages.yml"}
PUBLICATION_GUIDES = {"README.md", "SUPERVISOR.md", "RESEARCHER.md"}
FAMILIES = set("WSJTDBGPAKFM")
STATUSES = {"direction", "record", "open", "proved", "failure", "park", "barrier", "correction", "reopened"}
LEGACY_DIGEST = "9196836738983bea17d237228a22ec44c7d260544f4fedcb5e9cab5c0e2b8ad9"
LEGACY_REV = "e8452e3c565e750bec0821198d2f402492a59690"


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])


def read_model(page):
    if page.count(MARK) != 1:
        raise ValueError("expected the research history in the published HTML")
    return json.loads(page.split(MARK, 1)[1].split("</script>", 1)[0])


def publication_only(paths):
    paths = set(paths)
    # Only allow the companion guides when a knowledge-index change is present.
    ontology = {p for p in paths if p.startswith("graph/knowledge/") or p in
                {"graph/ontology.py", "graph/evaluate_ontology.py", "graph/test_ontology.py"}}
    if ontology:
        paths -= {".gitignore", "skills/supervisor/SKILL.md", "skills/researcher/SKILL.md"}
        paths = {p for p in paths if not p.startswith("graph/math/")}
    publication = ontology | {p for p in paths if p in PUBLICATION_FILES or p.startswith(("catalogue/", "metrics/search-checkpoints/"))
                   or p in {"CONTENTS.md", "graph/result_catalogue.py", "graph/search_archive.py"}}
    return bool(publication) and paths <= publication | PUBLICATION_GUIDES


def publication_entry(row):
    return publication_only(ref.split(":", 1)[1] for ref in row["evidence"])


def migrate_publication_index(model):
    # The first repository-wide index included the Pages setup as a research finding.
    if model.get("coverage") != "repository-v1":
        return model
    discarded = [row for row in model["entries"] if publication_entry(row)]
    entries = [row for row in model["entries"] if not publication_entry(row)]
    commits = [r for r in model["commits"] if not publication_only(p for _, p in r["files"])]
    revs = {r["rev"] for r in commits}
    unused = {ref for row in discarded for ref in row["evidence"]}
    unused.difference_update(ref for row in entries for ref in row["evidence"])
    refs = {key: blob for key, blob in model["refs"].items() if key not in unused}
    used_blobs = set(refs.values())
    return {**model, "coverage": "repository-v2", "entries": entries, "commits": commits,
            "order": [rev for rev in model["order"] if rev in revs], "refs": refs,
            "blobs": {key: blob for key, blob in model["blobs"].items() if key in used_blobs}}


def read_committed(page):
    path = page.relative_to(ROOT).as_posix()
    if subprocess.run(["git", "-C", ROOT, "cat-file", "-e", "HEAD:" + path],
                      stderr=subprocess.DEVNULL).returncode == 0:
        return git("show", "HEAD:" + path).decode()
    return None


def protect_legacy(page):
    parts = []
    for start, end in [('<div id="graphic">', '</div></section>'),
                       ('id="metapack">', '</script>'), ('id="docpack">', '</script>'),
                       ('id="mmd">', '</textarea>')]:
        parts.append(page.split(start, 1)[1].split(end, 1)[0])
    if hashlib.sha256("\0".join(parts).encode()).hexdigest() != LEGACY_DIGEST:
        raise ValueError("the historical map, cases, Mermaid or source snapshot changed")
    metadata = json.loads(gzip.decompress(base64.b64decode(parts[1])))
    return metadata["entries"]


def case_evidence_times(cases):
    # The frozen register groups records by source, not by date. Date each cited line
    # at the frozen revision, so later edits to the working documents cannot reorder it.
    files = {}
    times = {}
    for case in cases:
        path = case["src"]
        if path not in files:
            blame = git("blame", "--line-porcelain", LEGACY_REV, "--", path)
            files[path] = re.findall(rb"^committer-time (\d+)$", blame, re.MULTILINE)
        times[case["id"]] = int(files[path][case["line"] - 1])
    return times


def prefix(old, new, what):
    if new[:len(old)] != old:
        raise ValueError(f"{what} changed or disappeared. Append a linked correction instead.")


def reviewed_entries(rows, through, legacy):
    # Evidence from a concurrently merged branch may be outside the review snapshot.
    # Only a suffix can wait: the offline publication retains the ledger's exact order.
    later = set(git("rev-list", f"{through}..HEAD").decode().splitlines())
    first_pending = len(rows)
    seen = set(legacy)
    checked = set()
    checked_commits = set()
    for index, row in enumerate(rows):
        key = row["id"]
        if not re.fullmatch(r"[a-z][a-z0-9-]*", key) or key in seen:
            raise ValueError(f"invalid or duplicate ID {key}")
        if row["parent"] not in seen | FAMILIES | {"root"} or row["status"] not in STATUSES:
            raise ValueError(f"unknown parent or outcome for {key}")
        if any(ref not in seen for ref in row.get("relates", [])):
            raise ValueError(f"unresolved earlier record for {key}")
        if not row["title"].strip() or not row["reason"].strip() or not row["evidence"]:
            raise ValueError(f"missing finding, reason or evidence for {key}")
        for evidence in row["evidence"]:
            rev, path = evidence.split(":", 1)
            if not re.fullmatch("[a-f0-9]{40}", rev) or not path or path.startswith("/"):
                raise ValueError(f"expected a commit-pinned file for {key}")
            if rev not in checked_commits:
                if rev not in later:
                    git("merge-base", "--is-ancestor", rev, through)
                checked_commits.add(rev)
            if rev in later:
                first_pending = min(first_pending, index)
            if evidence not in checked:
                if git("cat-file", "-t", evidence).strip() != b"blob":
                    raise ValueError(f"missing evidence for {key}: {evidence}")
                checked.add(evidence)
        seen.add(key)
    if first_pending < len(rows):
        git("merge-base", "--is-ancestor", through, "HEAD")
    return rows[:first_pending]


def history(revisions):
    raw = git("-c", "log.showSignature=false", "log", "--full-history",
              "--diff-merges=first-parent", "--reverse", "--topo-order", "--no-renames",
              "-z", "--format=%x1e%H%x00%cs%x00%s", "--name-status", revisions, "--", ".")
    records = []
    for section in raw.split(b"\x1e")[1:]:
        parts = section.rstrip(b"\0").split(b"\0", 3)
        sha, date, subject = parts[:3]
        paths = parts[3] if len(parts) == 4 else b""
        fields = paths.lstrip(b"\n").split(b"\0") if paths.strip(b"\n") else []
        if len(fields) % 2:
            raise ValueError(f"invalid Git path list for {sha!r}")
        files = [[kind.decode(), os.fsdecode(path)] for kind, path in zip(fields[::2], fields[1::2])]
        changed = {path for _, path in files}
        if not files or publication_only(changed):
            continue
        if changed == {"README.md"}:
            patch = git("show", "--format=", "--no-show-signature", "--unified=0", sha.decode(), "--", "README.md")
            lines = [line[1:] for line in patch.splitlines() if line.startswith((b"+", b"-"))
                     and not line.startswith((b"+++", b"---")) and line[1:].strip()]
            if lines and all(b"graph/research-tree.html" in line or
                             b"amcnamara.github.io/__research/" in line for line in lines):
                continue
        records.append({"rev": sha.decode(), "date": date.decode(), "title": subject.decode(),
                        "files": [f for f in files if f[1] not in PUBLICATION_FILES]})
    return records


def verify_blob(blob, packed):
    data = gzip.decompress(base64.b64decode(packed, validate=True))
    header = f"blob {len(data)}\0".encode()
    if hashlib.sha1(header + data).hexdigest() != blob:
        raise ValueError(f"pinned evidence differs from Git blob {blob}")


def pinned_sources(rows, model):
    refs = dict(model.get("refs", {}))
    blobs = dict(model.get("blobs", {}))
    for blob, packed in blobs.items():
        verify_blob(blob, packed)
    for row in rows:
        for ref in row["evidence"]:
            blob = git("rev-parse", "--verify", ref).decode().strip()
            refs[ref] = blob
            if blob not in blobs:
                compressed = gzip.compress(git("cat-file", "blob", blob), compresslevel=6, mtime=0)
                blobs[blob] = base64.b64encode(compressed).decode()
    return refs, blobs


def js_json(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")


def table(path, header):
    lines = path.read_text().splitlines()
    if not lines or lines[0] != "\t".join(header):
        raise ValueError(f"expected {header} in {path}")
    for n, line in enumerate(lines[1:], 2):
        cells = line.split("\t")
        if len(cells) != len(header) or not all(cells):
            raise ValueError(f"malformed row {path}:{n}")
        yield cells


def decision_names():
    names = {}
    slugs = set()
    for key, slug, title in table(ROOT / "catalogue/archive-decisions.tsv", ["decision", "slug", "title"]):
        if key in names or slug in slugs or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug):
            raise ValueError(f"invalid archive decision {key} -> {slug}")
        names[key] = {"slug": slug, "title": title}
        slugs.add(slug)
    return names


def archive_navigation(rows):
    # Keep the editorial labels separate from the append-only history and its pinned sources.
    names = decision_names()
    ids = {row["id"] for row in rows}
    if names.keys() - ids or any(item["slug"] in ids for item in names.values()):
        raise ValueError("unknown decision or conflicting bookmark in archive-decisions.tsv")
    reports = {}
    topic = None
    for line in (ROOT / "archive/README.md").read_text().splitlines():
        if line.startswith("## "):
            topic = line[3:].strip()
        elif line.startswith("- ["):
            link = re.fullmatch(r"- \[(.+?)\]\(([\w-]+/[\w-]+\.md)\)(?: · (.+))?", line)
            if not topic or not link:
                raise ValueError(f"expected a report under an archive topic: {line}")
            title, dest, date = link.groups()
            path = "archive/" + dest
            if path in reports or not (ROOT / path).is_file():
                raise ValueError(f"missing or duplicate archive report: {path}")
            reports[path] = {"topic": topic, "title": title, "date": date}
    moves = {}
    for old, new in table(ROOT / "catalogue/archive-moves.tsv", ["previous", "current"]):
        if old in moves or new not in reports or old in reports:
            raise ValueError(f"invalid report link {old} -> {new}")
        moves[old] = new
    return {"reports": reports, "moves": moves, "decisions": names}


def render_navigation(page, rows):
    if page.count(NAV) != 1:
        raise ValueError("expected one archive navigation block")
    head, tail = page.split(NAV)
    return head + NAV + js_json(archive_navigation(rows)) + "</script>" + tail.split("</script>", 1)[1]


def update(through, check):
    through = git("rev-parse", "--verify", through + "^{commit}").decode().strip()
    page = HTML.read_text()
    cases = protect_legacy(page)
    legacy = {"case/" + row["id"] for row in cases}
    model = migrate_publication_index(read_model(page))
    old = model["through"]
    git("merge-base", "--is-ancestor", old or LEGACY_REV, through)
    ledger = [json.loads(line) for line in LEDGER.read_text().splitlines() if line.strip()]
    ledger = [row for row in ledger if not publication_entry(row)]
    rows = reviewed_entries(ledger, through, legacy)
    prefix(model["entries"], rows, "Published decisions")
    previous = read_committed(HTML)
    if previous:
        saved = migrate_publication_index(read_model(previous))
        prefix(saved["commits"], model["commits"], "Published research commits")
        prefix(saved["entries"], rows, "Committed decisions")
        git("merge-base", "--is-ancestor", saved["through"], old)
    backfill = model.get("coverage") != "repository-v2"
    new = history(through if backfill or not old else f"{old}..{through}")
    archived = {r["rev"] for r in model["commits"]}
    additions = [r for r in new if r["rev"] not in archived]
    cutoff = through if additions or rows != model["entries"] or not old else old
    refs, blobs = pinned_sources(rows, model)
    records = model["commits"] + additions
    if backfill:
        order = [r["rev"] for r in new]
        # A pre-existing record remains available even if Git now presents a different lineage.
        known = set(order)
        order = [r["rev"] for r in records if r["rev"] not in known] + order
    else:
        order = model["order"] + [r["rev"] for r in additions]
    contents = ('{"coverage":"repository-v2","caseTimes":' + js_json(case_evidence_times(cases)) +
                ',"order":' + js_json(order) + ',"through":' + js_json(cutoff) + ',"entries":[\n' +
                ',\n'.join(map(js_json, rows)) + '\n],"commits":[\n' +
                ',\n'.join(map(js_json, records)) + '\n],"refs":' + js_json(refs) +
                ',"blobs":' + js_json(blobs) + '}')
    head, rest = page.split(MARK, 1)
    result = head + MARK + contents + "</script>" + rest.split("</script>", 1)[1]
    result = render_navigation(result, rows)
    if check and result != page:
        raise ValueError("research-tree.html is stale. Run the same command without --check.")
    if result != page:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=HERE, delete=False) as f:
            name = f.name
            try:
                f.write(result)
                f.flush()
                os.fchmod(f.fileno(), HTML.stat().st_mode & 0o777)
                os.replace(name, HTML)
            finally:
                Path(name).unlink(missing_ok=True)
    pending = len(ledger) - len(rows)
    print(f"{cutoff[:12]} · {len(rows)} decisions · {len(records)} research commits · "
          f"{len(additions)} newly indexed" + (f" · {pending} pending" if pending else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", required=True, help="reviewed Git revision")
    parser.add_argument("--check", action="store_true", help="validate publication without editing it")
    parser.add_argument("--audit-slot", help="rebuild the Lean search at the same revision and log its manifest for this UTC slot")
    args = parser.parse_args()
    common = Path(os.fsdecode(git("rev-parse", "--path-format=absolute", "--git-common-dir")).strip())
    with (common / "research-tree.lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        try:
            reviewed = git("rev-parse", "--verify", args.through + "^{commit}").decode().strip()
            update(reviewed, args.check)
            if args.audit_slot:
                from search_checkpoint import rebuild
                print("Lean search manifest receipt", rebuild(reviewed, args.audit_slot, args.check))
        except (ValueError, KeyError, IndexError, OSError, subprocess.CalledProcessError) as error:
            parser.exit(1, f"Research tree: {error}\n")
