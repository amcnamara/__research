"""Coordinate hourly audits, half-hour alignment and quarter-hour ticket checks."""

import argparse
from contextlib import closing
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import time
import uuid


LEASE_SECONDS = 3600


def scheduled_time(value):
    try:
        instant = datetime.fromisoformat(value.replace("Z", "+00:00"))
        if instant.utcoffset() is None:
            raise ValueError
    except ValueError:
        raise argparse.ArgumentTypeError("supply an ISO 8601 scheduled time with a UTC offset")
    return instant.astimezone(timezone.utc)


def utc(seconds):
    return datetime.fromtimestamp(seconds, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def kind(slot):
    return {"00": "audit", "15": "refill", "30": "alignment", "45": "refill"}[slot[14:16]]


def describe(status, slot, **fields):
    # Keep 'hour' compatible with the original hourly runner.
    return {"status": status, "hour": slot[:13] + ":00:00Z", "slot": slot, "kind": kind(slot), **fields}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def focused(repo, slot):
    """Only the latest opt-in window may replace a scheduled rebuild with a proof check."""
    primary = git(repo, "worktree", "list", "--porcelain", "-z").split(b"\0", 1)[0]
    path = Path(os.fsdecode(primary[len(b"worktree "):])) / ".tasks/research/tickets.sqlite3"
    if not path.is_file():
        return False
    with closing(sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=5)) as db:
        if not db.execute("SELECT 1 FROM sqlite_master WHERE name='focus_limits'").fetchone():
            return False
        return bool(db.execute(
            """SELECT 1 FROM focus_limits JOIN research_windows w USING(id)
               WHERE w.rowid=(SELECT max(rowid) FROM research_windows)
               AND w.opened_at<=? AND ?<ends_at+900""",
            (scheduled_time(slot).timestamp(), scheduled_time(slot).timestamp())).fetchone())


def inputs(repo, db, slot):
    mode = kind(slot)
    # Refills use the last full audit. They never consume an alignment's handoffs.
    previous = db.execute("""SELECT s.head, s.event_id FROM scans s JOIN audits a USING(slot)
                             WHERE a.receipt IS NOT NULL AND s.slot < ?
                             AND (s.slot LIKE '%:00:00Z' OR (?='alignment' AND s.slot LIKE '%:30:00Z'))
                             ORDER BY s.slot DESC LIMIT 1""", (slot, mode)).fetchone()
    # An expired hourly lease can already have a signed decision and a prepared
    # index for its original revision. Preserve that revision and its event cursor.
    frozen = None
    if mode == "audit":
        frozen = db.execute("SELECT head FROM scans WHERE slot=?", (slot,)).fetchone()
    head = frozen[0] if frozen else git(repo, "rev-parse", "--verify", "HEAD").decode().strip()
    primary = git(repo, "worktree", "list", "--porcelain", "-z").split(b"\0", 1)[0]
    if not primary.startswith(b"worktree "):
        raise ValueError("cannot locate the primary checkout")
    board = Path(os.fsdecode(primary[len(b"worktree "):])) / ".tasks" / "research" / "tickets.sqlite3"
    events = []
    ready = None
    last = 0
    if not frozen and board.is_file():
        with closing(sqlite3.connect(board.resolve().as_uri() + "?mode=ro", uri=True, timeout=5)) as tickets:
            tickets.execute("BEGIN")
            # A new board can exist briefly before the worker initializes the schema.
            if tickets.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='events'").fetchone():
                last = tickets.execute("SELECT coalesce(max(seq), 0) FROM events").fetchone()[0]
                if mode == "refill":
                    ready = tickets.execute("SELECT count(*) FROM tickets WHERE state='open'").fetchone()[0]
                if mode == "alignment" or (mode == "refill" and ready <= 2):
                    if previous and previous[1] <= last:
                        condition, start = "seq > ?", previous[1]
                    else:
                        condition = "at >= ?"
                        start = int(scheduled_time(slot).timestamp()) - 3600
                    tickets.row_factory = sqlite3.Row
                    events = [dict(row) for row in tickets.execute(
                        "SELECT seq, ticket, action, owner, note FROM events WHERE " + condition +
                        " AND action IN ('checkpoint','release','close') ORDER BY seq", (start,))]
    if not frozen:
        db.execute("INSERT OR REPLACE INTO scans(slot, head, event_id) VALUES(?,?,?)", (slot, head, last))
    result = {"previous_head": previous[0] if previous else None, "head": head, "handoffs": events}
    if focused(repo, slot):
        result["focused"] = "Only the current proof question. No benchmark or index rebuild."
    elif (Path(repo) / "graph" / "research-tree.html").is_file():
        if mode == "audit":
            result["research_tree"] = (
                "Reread the cumulative research tree instructions in SUPERVISOR.md. "
                "Refresh the clickable HTML through the reviewed revision, retain historical "
                "attempts and reasons, and publish it with this audit. Pass the scheduled "
                "UTC slot to the rebuild so the Lean search manifest is recorded."
            )
        elif mode == "alignment" and previous and previous[0] and git(
            repo, "diff", "--name-only", previous[0], head, "--", "SUPERVISOR.md"
        ).strip():
            result["research_tree"] = (
                "The project brief changed. Reread SUPERVISOR.md for the cumulative tree "
                "publication due at the next full audit. This slot remains an alignment check."
            )
    if mode == "refill":
        result["ready_tickets"] = ready
    return result


def claim(db, args, now):
    minute = 0 if args.audit else (args.time.minute // 15) * 15
    slot = utc(args.time.replace(minute=minute, second=0, microsecond=0).timestamp())
    # Later audits cover all earlier slots. Small checks only supersede their own mode.
    existing = db.execute("""SELECT slot, receipt FROM audits WHERE slot>=? AND receipt IS NOT NULL
                             AND (slot LIKE '%:00:00Z' OR (?='alignment' AND slot LIKE '%:30:00Z')
                                  OR (?='refill' AND substr(slot,15,2) IN ('15','45')))
                             ORDER BY slot DESC LIMIT 1""", (slot, kind(slot), kind(slot))).fetchone()
    if existing:
        return describe("completed" if existing[0] == slot else "superseded", existing[0], receipt=existing[1])
    active = db.execute("SELECT slot, expires FROM audits WHERE expires>?", (now,)).fetchone()
    if active:
        live, expires = active
        priority = {"refill": 0, "alignment": 1, "audit": 2}
        if priority[kind(slot)] > priority[kind(live)]:
            db.execute("UPDATE audits SET token=NULL, expires=NULL WHERE slot=?", (live,))
        else:
            return describe("busy", live, expires=utc(expires))
    token = uuid.uuid4().hex
    # A scheduled full audit can immediately take priority over a half-hour check.
    expires = now + LEASE_SECONDS
    db.execute("""INSERT INTO audits(slot, token, expires) VALUES(?, ?, ?)
                  ON CONFLICT(slot) DO UPDATE SET token=excluded.token, expires=excluded.expires""",
               (slot, token, expires))
    try:
        changes = inputs(args.repo, db, slot)
    except (OSError, subprocess.CalledProcessError, sqlite3.Error) as error:
        # A missing or temporarily unavailable research board must not block a full audit.
        changes = {"scan_error": str(error)}
    changes["project_mandate"] = (
        "Read the current SUPERVISOR.md and repository instructions for the resource budget, "
        "route allocation, proof priorities and stopping condition. They supersede older "
        "project directions copied into a scheduled prompt."
    )
    return describe("acquired", slot, token=token, expires=utc(expires), inputs=changes)


def act(db, args, now):
    if args.action == "claim":
        return claim(db, args, now)
    if args.action in ("alignment-log", "refill-log"):
        minutes = ("30", "30") if args.action == "alignment-log" else ("15", "45")
        rows = db.execute("""SELECT slot, receipt FROM audits WHERE substr(slot,15,2) IN (?,?)
                             AND receipt IS NOT NULL AND slot>=? ORDER BY slot""", (*minutes, utc(now - 86400)))
        return [{"slot": slot, "receipt": receipt} for slot, receipt in rows]
    active = db.execute("SELECT slot FROM audits WHERE token=? AND expires>?", (args.token, now)).fetchone()
    if not active:
        raise ValueError("lease expired or changed hands; inspect current ownership before continuing")
    slot = active[0]
    if args.action == "renew":
        db.execute("UPDATE audits SET expires=? WHERE slot=?", (now + LEASE_SECONDS, slot))
        return describe("renewed", slot, expires=utc(now + LEASE_SECONDS))
    if args.action == "release":
        db.execute("DELETE FROM scans WHERE slot=?", (slot,))
        db.execute("DELETE FROM audits WHERE slot=?", (slot,))
        return describe("released", slot)
    if not args.receipt.strip():
        raise ValueError("give the audit location or the alignment outcome")
    receipt = args.receipt
    rebuild = Path("metrics/search-checkpoints/rebuilds") / (slot.replace(":", "") + ".json")
    if kind(slot) == "audit" and not focused(args.repo, slot) and git(args.repo, "ls-tree", "--full-tree", "-d", "HEAD", "--",
                                     "metrics/search-checkpoints").strip():
        publication = git(args.repo, "log", "-1", "--no-show-signature", "--format=%H", "HEAD", "--",
                          f":(top){rebuild}").decode().strip()
        if not publication:
            raise ValueError(f"commit the search rebuild receipt {rebuild} before finishing the audit")
        record = json.loads(git(args.repo, "show", f"{publication}:{rebuild}"))
        manifest = record["manifest"]
        digest = hashlib.sha256(git(args.repo, "show", f"{publication}:{manifest}")).hexdigest()
        if record["scheduled_utc"] != slot or digest != record["manifest_sha256"]:
            raise ValueError(f"search manifest disagrees with the committed rebuild receipt {rebuild}")
        receipt += f" | Lean search {publication}:{rebuild} -> {manifest} sha256 {digest}"
        reviewed = record["reviewed_commit"]
        if git(args.repo, "ls-tree", "--full-tree", reviewed, "--", "metrics/lean-search-benchmark/suite.json").strip():
            accuracy = record.get("accuracy")
            if not accuracy:
                raise ValueError("missing search benchmark results for the reviewed revision")
            suite = git(args.repo, "rev-parse", f"{reviewed}:metrics/lean-search-benchmark").decode().strip()
            scorer = git(args.repo, "rev-parse", f"{reviewed}:graph/lean_search_benchmark.py").decode().strip()
            for entry in [accuracy] + ([accuracy["comparison"]] if "comparison" in accuracy else []):
                raw = git(args.repo, "show", f"{publication}:{entry['results']}")
                scores = json.loads(raw)
                if (hashlib.sha256(raw).hexdigest() != entry["sha256"]
                        or (scores["suite_tree"], scores["scorer_blob"]) != (suite, scorer)):
                    raise ValueError("committed search benchmark results disagree with the rebuild receipt")
                if entry is accuracy and (accuracy["summary"] != scores["summary"]
                                          or (accuracy["suite_tree"], accuracy["scorer_blob"]) != (suite, scorer)):
                    raise ValueError("search benchmark summary or version disagrees with its score file")
            receipt += f" | Search benchmark {suite} {accuracy['results']} sha256 {accuracy['sha256']}"
    db.execute("UPDATE audits SET token=NULL, expires=NULL, receipt=? WHERE slot=?", (receipt, slot))
    return describe("completed", slot, receipt=receipt)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=".", help="checkout or linked worktree")
    sub = parser.add_subparsers(dest="action", required=True)
    request = sub.add_parser("claim")
    request.add_argument("time", type=scheduled_time, help="scheduled time with offset")
    request.add_argument("--audit", action="store_true", help="explicit one-off full audit for this UTC hour")
    sub.add_parser("alignment-log", help="completed alignment receipts in the last 24 hours")
    sub.add_parser("refill-log", help="completed ticket checks in the last 24 hours")
    for action in ("renew", "release", "finish"):
        command = sub.add_parser(action)
        command.add_argument("token", help="token returned by this worker's claim")
        if action == "finish":
            command.add_argument("receipt", help="audit reference, quiet, or ticket and evidence for a redirect")
    args = parser.parse_args()
    common = os.fsdecode(git(args.repo, "rev-parse", "--path-format=absolute", "--git-common-dir")).strip()
    with closing(sqlite3.connect(Path(common) / "research-supervisor.sqlite3", timeout=15)) as db:
        with db:
            db.execute("BEGIN IMMEDIATE")
            db.execute("CREATE TABLE IF NOT EXISTS audits (slot TEXT PRIMARY KEY, token TEXT UNIQUE, "
                       "expires INTEGER, receipt TEXT)")
            db.execute("CREATE TABLE IF NOT EXISTS scans (slot TEXT PRIMARY KEY, head TEXT NOT NULL, "
                       "event_id INTEGER NOT NULL)")
            result = act(db, args, int(time.time()))
    print(json.dumps(result))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, sqlite3.Error, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
