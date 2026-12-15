"""Describe a cohort's board traffic. No sampling, wall-clock inference of effort or board writes."""

import argparse
import sqlite3
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

from compare_admission_windows import board_path


def summarize(db, window, coordinator=None):
    dates = db.execute(
        "SELECT opened_at, closes_at FROM research_windows WHERE id=?", (window,)
    ).fetchone()
    if dates is None:
        raise ValueError(f"unknown window {window!r}")
    start, stop = dates
    rows = db.execute(
        """
        SELECT t.id, t.verifies, e.action, e.at, e.owner, e.note
        FROM events e JOIN tickets t ON t.id=e.ticket
        WHERE t.id IN (SELECT ticket FROM events WHERE action='add' AND at>=? AND at<?)
        ORDER BY e.seq
    """,
        dates,
    )
    claims = Counter()
    checks = Counter()
    first, closed, parents = {}, {}, {}
    admin = set()
    for ticket, parent, action, at, owner, note in rows:
        parents[ticket] = parent
        if action == "claim":
            first.setdefault(ticket, at)
            claims[ticket] += 1
        elif action == "checkpoint":
            checks[ticket] += 1
        elif action == "close":
            closed[ticket] = (at, owner)
            if note.startswith("Administrative correction."):
                admin.add(ticket)
    research = closed.keys() - admin
    if coordinator and coordinator not in {closed[key][1] for key in research}:
        raise ValueError(
            "coordinator must match a full closing owner ID in this cohort"
        )
    by_owner = defaultdict(list)
    linked = Counter()
    for key in sorted(research):
        _, owner = closed[key]
        if owner != coordinator:
            by_owner[owner].append(key)
            if parents[key]:
                linked[owner] += 1
    # A multi-claim interval can include an abandoned lease or another owner.
    eligible = {k for keys in by_owner.values() for k in keys if claims[k] == 1}
    elapsed = [closed[k][0] - first[k] for k in eligible]
    gaps = []
    for keys in by_owner.values():
        ordered = sorted((first[k], closed[k][0]) for k in keys if k in eligible)
        for i in range(1, len(ordered)):
            gap = ordered[i][0] - ordered[i - 1][1]
            if gap >= 0:
                gaps.append(gap)
    return {
        "admission seconds": stop - start,
        "admitted": len(parents),
        "outstanding": len(parents) - len(closed),
        "administrative corrections": len(admin),
        "research closed including any coordinator": len(research),
        "coordinator research excluded below": len(research)
        - sum(map(len, by_owner.values())),
        "closing owners": len(by_owner),
        "research closed by these owners": sum(map(len, by_owner.values())),
        "checkpoints on their closed tickets": sum(
            checks[k] for ks in by_owner.values() for k in ks
        ),
        "linked checks": sum(linked.values()),
        "largest linked count by one owner": max(linked.values(), default=0),
        "single-claim closed tickets": len(elapsed),
        "median claim to close seconds": median(elapsed) if elapsed else None,
        "longest claim to close seconds": max(elapsed, default=None),
        "at least three hours claim to close": sum(t >= 10800 for t in elapsed),
        "median gap between single-claim tickets in seconds": median(gaps)
        if gaps
        else None,
        "last return past cutoff seconds including coordinator": max(
            [0] + [closed[k][0] - stop for k in research]
        ),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("window")
    parser.add_argument(
        "--coordinator", help="exclude this exact owner from researcher statistics"
    )
    parser.add_argument("--board", type=Path, default=None)
    args = parser.parse_args()
    path = args.board.resolve() if args.board else board_path()
    with sqlite3.connect(path.as_uri() + "?mode=ro", uri=True) as db:
        db.execute("BEGIN")
        for key, value in summarize(db, args.window, args.coordinator).items():
            print(key, value, sep="\t")
