"""Elapsed times for whole admission cohorts. Uses the local board read-only."""
import sqlite3
import subprocess
from argparse import ArgumentParser
from pathlib import Path
from statistics import median
from time import time


def cohort(db, name, seconds, now):
    window = db.execute('SELECT opened_at,closes_at FROM research_windows WHERE id=?',
                        (name,)).fetchone()
    if window is None:
        raise ValueError(f"unknown research window {name!r}")
    start, end = window
    if not 0 < seconds <= end - start:
        raise ValueError("requested duration must fit the admission window")
    cutoff = start + seconds
    records = db.execute("""
        SELECT ticket, min(at) FILTER (WHERE action='add') AS issued,
               min(at) FILTER (WHERE action='claim') AS claimed,
               min(at) FILTER (WHERE action='close') AS closed
        FROM events WHERE at >= ? AND at <= ?
        GROUP BY ticket HAVING issued < ? ORDER BY issued, min(seq)
    """, (start, now, cutoff)).fetchall()
    complete = (now >= cutoff and records and
                all(claimed is not None and closed is not None
                    for _, _, claimed, closed in records))
    return {
        "admissions": len(records),
        "closed before cutoff": sum(c is not None and c < cutoff for *_, c in records),
        "awaiting claim": sum(b is None for _, _, b, _ in records),
        "awaiting return incl unclaimed": sum(c is None for *_, c in records),
        "admission to return median seconds": median(c-a for _, a, _, c in records) if complete else None,
        "first claim to return median seconds": median(c-b for _, _, b, c in records) if complete else None,
    }


def board_path():
    root = Path(subprocess.check_output(
        ['git', 'rev-parse', '--path-format=absolute', '--git-common-dir'],
        cwd=Path(__file__).resolve().parent, text=True).strip()).parent
    return root / '.tasks/research/tickets.sqlite3'


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("windows", nargs="+")
    parser.add_argument("--minutes", type=int, default=120)
    args = parser.parse_args()
    board = board_path()
    with sqlite3.connect(board.as_uri() + '?mode=ro', uri=True) as db:
        db.execute('BEGIN')
        now = int(time())
        for name in args.windows:
            print(name, cohort(db, name, 60*args.minutes, now))
