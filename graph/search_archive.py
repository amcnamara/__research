"""Search project evidence and the primary checkout's ticket history using SQLite FTS5."""

import argparse
import json
import os
import re
import sqlite3
import subprocess
import sys
import time
from contextlib import closing
from pathlib import Path

from update_research_tree import HTML, LEDGER, LEGACY_REV, ROOT, protect_legacy, read_model

sys.path.insert(0, str(ROOT / "skills/start-researcher/scripts"))
from tickets import board_path, report


SOURCES = ("tree", "ticket", "note", "code", "lean", "catalogue")
STOP_WORDS = set("a an and are as at be by do for from how in into is it of on or "
                 "such that the their them there these to until we what when where which with".split())
DECLARATION = re.compile(r"^(?:def |class |(?:private |protected )?(?:theorem|lemma|def|structure) )")


def passages(path):
    """Keep links on real lines and code snippets near their declarations."""
    block = []
    with path.open(encoding="utf-8") as stream:
        for line_no, line in enumerate(stream, 1):
            line = line.strip("\n")
            if block and (not line.strip() or len(block) >= 20 or DECLARATION.match(line)):
                yield start, "\n".join(block)
                block.clear()
            if line.strip():
                if not block:
                    start = line_no
                block.append(line)
    if block:
        yield start, "\n".join(block)


def file_rows(sources):
    tracked = subprocess.check_output(["git", "-C", ROOT, "ls-files", "-z"])
    for name in os.fsdecode(tracked).split("\0"):
        path = Path(name)
        if not path.parts:
            continue
        area = path.parts[0]
        if path.suffix == ".md" and (len(path.parts) == 1 or area in {"branches", "archive", "graph", "metrics"}):
            kind = "note"
        elif area == "experiments" and path.suffix in {".py", ".cpp"}:
            kind = "code"
        elif area == "lean" and path.suffix == ".lean":
            kind = "lean"
        else:
            continue
        if kind not in sources or (ROOT / path).is_symlink():
            continue
        title = path.stem.replace("-", " ").replace("_", " ")
        try:
            for line_no, passage in passages(ROOT / path):
                yield title, passage, f"{name}:{line_no}", name, ""
        except FileNotFoundError:
            continue  # A tracked file may be removed in the working tree.


def catalogue_rows():
    from result_catalogue import CAT, SUBJECTS, page_id, table

    families = {num: (SUBJECTS[int(subject)], title)
                for num, subject, title in table(CAT / "families.tsv", ["family", "subject", "title"])}
    for key, num in table(CAT / "members.tsv", ["record", "family"]):
        subject, title = families[num]
        target = f"catalogue/results/{page_id(num)}.md#result-{num}"
        terms = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", key).replace("-", " ").replace("_", " ")
        yield f"{num} {title}", f"{subject} {terms}", target, target, key


def tree_rows():
    with LEDGER.open(encoding="utf-8") as stream:
        for line_no, line in enumerate(stream, 1):
            if line.strip():
                entry = json.loads(line)
                key = "tree/" + entry["id"]
                yield (entry["title"], entry["status"] + " " + entry["reason"],
                       key, key, f"graph/research-tree.jsonl:{line_no}  " + " ".join(entry["evidence"]))
    page = HTML.read_text(encoding="utf-8")
    for case in protect_legacy(page):
        key = "case/" + case["id"]
        yield (case["title"], case["status"] + " " + case["note"], key, key,
               f"{LEGACY_REV}:{case['src']}:{case['line']}")
    for commit in read_model(page)["commits"]:
        key = "commit/" + commit["rev"][:12]
        changes = "\n".join(" ".join(change) for change in commit["files"])
        yield "", commit["title"] + "\n" + changes, key, key, "git show " + commit["rev"]


def ticket_rows():
    path = board_path(ROOT)
    if not path.exists():
        print("No local ticket board found in the primary checkout.", file=sys.stderr)
        return
    with closing(sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)) as db:
        db.execute("BEGIN")  # Tickets and events belong to the same read snapshot.
        db.row_factory = sqlite3.Row
        status = {}
        now = int(time.time())
        for row in db.execute("SELECT * FROM tickets"):
            ticket = report(row, now)
            key = "ticket/" + ticket["id"]
            status[key] = ticket["state"]
            if ticket["state"] == "active":
                status[key] += " · owner " + ticket["owner"]
            details = "\n".join(ticket[field] for field in ("question", "family", "test", "handoff"))
            yield ticket["id"], details, key, key, status[key]
        for seq, ticket, action, note in db.execute("SELECT seq, ticket, action, note FROM events"):
            key = "ticket/" + ticket
            yield ticket, note, f"{key} (event {seq}, {action})", key, status[key]


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog=(
        "Search words are ranked with English stemming. File locations refer to this checkout. "
        "To open a ticket and its events run python3 skills/start-researcher/scripts/tickets.py show ID."
    ))
    parser.add_argument("query", nargs="+")
    parser.add_argument("--source", choices=SOURCES, action="append",
                        help="restrict sources (repeatable); tree includes historical cases and commit summaries")
    parser.add_argument("--limit", type=int, default=6)
    args = parser.parse_args()
    terms = [t for t in re.findall(r"[^\W_]+", " ".join(args.query).casefold()) if t not in STOP_WORDS]
    if not terms or args.limit < 1:
        parser.error("supply a searchable term and a positive limit")
    query = " OR ".join(f'"{term}"' for term in dict.fromkeys(terms))
    sources = set(args.source or SOURCES)
    with closing(sqlite3.connect(":memory:")) as index:
        index.execute("CREATE VIRTUAL TABLE docs USING fts5(title, passage, target UNINDEXED, "
                      "group_key UNINDEXED, evidence UNINDEXED, tokenize='porter unicode61')")
        insert = "INSERT INTO docs VALUES (?, ?, ?, ?, ?)"
        if "catalogue" in sources:
            index.executemany(insert, catalogue_rows())
        if "tree" in sources:
            index.executemany(insert, tree_rows())
        if "ticket" in sources:
            index.executemany(insert, ticket_rows())
        if sources.intersection(("note", "code", "lean")):
            index.executemany(insert, file_rows(sources))
        hits = index.execute(
            "SELECT target, group_key, evidence, snippet(docs, 1, '', '', ' … ', 32) "
            "FROM docs WHERE docs MATCH ? ORDER BY bm25(docs, 1.0, 1.0), rowid", (query,)
        )
        seen = set()
        for target, group_key, evidence, excerpt in hits:
            if group_key in seen:
                continue
            seen.add(group_key)
            print(target, "  " + " ".join(excerpt.split()), sep="\n")
            if evidence:
                print("  " + evidence)
            if len(seen) == args.limit:
                break
        if not seen:
            print("No matching records.")


if __name__ == "__main__":
    main()
