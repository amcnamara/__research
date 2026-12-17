"""One live research lease per ticket and per researcher in a shared local clone."""

import argparse
import json
import os
import re
import sqlite3
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path


LEASE_SECONDS = 60 * 60
SCHEMA = """
CREATE TABLE IF NOT EXISTS tickets (
    id TEXT PRIMARY KEY, question TEXT NOT NULL, family TEXT NOT NULL,
    test TEXT NOT NULL, verifies TEXT REFERENCES tickets(id),
    state TEXT NOT NULL DEFAULT 'open', owner TEXT, epoch INTEGER NOT NULL DEFAULT 0,
    claimed_at INTEGER, expires_at INTEGER, handoff TEXT NOT NULL DEFAULT ''
);
CREATE TABLE IF NOT EXISTS events (
    seq INTEGER PRIMARY KEY, ticket TEXT NOT NULL REFERENCES tickets(id),
    at INTEGER NOT NULL, action TEXT NOT NULL, owner TEXT, epoch INTEGER,
    note TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS research_windows (
    id TEXT NOT NULL UNIQUE, opened_at INTEGER NOT NULL, closes_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS fixed_cutoffs (
    id TEXT PRIMARY KEY REFERENCES research_windows(id)
);
CREATE TABLE IF NOT EXISTS focus_limits (
    id TEXT PRIMARY KEY REFERENCES fixed_cutoffs(id), supervisor TEXT NOT NULL,
    ends_at INTEGER NOT NULL, stopped_at INTEGER, reason TEXT, evidence TEXT, reporter TEXT
);
CREATE TRIGGER IF NOT EXISTS forbid_tickets_after_stop
BEFORE INSERT ON tickets
WHEN EXISTS(SELECT 1 FROM focus_limits
            WHERE id=(SELECT id FROM research_windows ORDER BY rowid DESC LIMIT 1)
            AND (stopped_at IS NOT NULL OR ends_at<=CAST(strftime('%s','now') AS INTEGER)))
BEGIN
    SELECT RAISE(ABORT, 'sprint stopped; no further work');
END;
CREATE TRIGGER IF NOT EXISTS preserve_fixed_cutoff
BEFORE UPDATE OF closes_at ON research_windows
WHEN NEW.closes_at != OLD.closes_at AND EXISTS(SELECT 1 FROM fixed_cutoffs WHERE id=OLD.id)
BEGIN
    SELECT RAISE(ABORT, 'fixed admission cutoff; late completion does not reopen admissions');
END;
CREATE TRIGGER IF NOT EXISTS research_window_ticket_cutoff
BEFORE INSERT ON tickets
WHEN (SELECT closes_at FROM research_windows ORDER BY rowid DESC LIMIT 1)
     <= CAST(strftime('%s', 'now') AS INTEGER)
BEGIN
    SELECT RAISE(ABORT, 'ticket creation closed for this run; finish previously issued work');
END;
"""


def nonempty(value):
    if not value.strip():
        raise argparse.ArgumentTypeError("expected nonempty text")
    return value.strip()


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=".", help="project checkout or linked Git worktree (default: current directory)")
    parser.add_argument("--owner", default=os.getenv("RESEARCHER_ID") or os.getenv("CODEX_THREAD_ID"))
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("window", help="report the latest admission window and outstanding work")
    commands.add_parser("resume", help="read the owner's compact recovery record without renewing the lease")
    start = commands.add_parser("start-window", help="start one named ticket-admission window")
    start.add_argument("id", type=nonempty, help="reusing the run ID preserves its current cutoff")
    start.add_argument("--hours", type=int, required=True)
    start.add_argument("--fixed-cutoff", action="store_true",
                       help="lock the admission deadline even while issued work is finishing")
    start.add_argument("--focus-hours", type=int, help="supervisor-only admissions, hard research end")
    halt = commands.add_parser("halt", help="stop a focused run now and preserve live work as parked")
    halt.add_argument("id", type=nonempty)
    halt.add_argument("reason", choices=["equal", "unequal", "exhausted"])
    halt.add_argument("evidence", type=nonempty)
    extend = commands.add_parser("extend-window", help="move the current open window's cutoff later")
    extend.add_argument("id", type=nonempty)
    extend.add_argument("--until", required=True, help="absolute ISO 8601 cutoff with a UTC offset")
    commands.add_parser("list").add_argument("--all", action="store_true", help="include completed tickets")
    commands.add_parser("show").add_argument("id")
    add = commands.add_parser("add")
    add.add_argument("id", help="stable lowercase scope slug")
    add.add_argument("--seen", type=int, required=True, help="catalog revision last reviewed")
    add.add_argument("--question", type=nonempty, required=True)
    add.add_argument("--family", type=nonempty, required=True)
    add.add_argument("--test", type=nonempty, required=True)
    add.add_argument("--verifies", help="parent ticket for a deliberately independent check")
    commands.add_parser("claim").add_argument("id", nargs="?", help="defaults to your live ticket, then oldest available")
    for action in ("checkpoint", "release", "close"):
        command = commands.add_parser(action)
        command.add_argument("id")
        command.add_argument("epoch", type=int, help="claim generation returned to this worker")
        command.add_argument("note", type=nonempty, help="result, evidence location, and next step or disposition")
    return parser.parse_args()


def board_path(repo):
    # Git lists the primary worktree first, including when called from a linked one.
    data = subprocess.check_output(["git", "-C", repo, "worktree", "list", "--porcelain", "-z"])
    first = data.split(b"\0", 1)[0]
    if not first.startswith(b"worktree "):
        raise ValueError("cannot locate the primary checkout")
    root = Path(os.fsdecode(first[len(b"worktree "):]))
    if subprocess.check_output(["git", "-C", root, "rev-parse", "--is-bare-repository"]).strip() == b"true":
        raise ValueError("the shared ticket board needs a primary working checkout")
    return root / ".tasks" / "research" / "tickets.sqlite3"


def utc(value):
    return datetime.fromtimestamp(value, timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def ticket(db, key):
    row = db.execute("SELECT * FROM tickets WHERE id=?", (key,)).fetchone()
    if row is None:
        raise ValueError(f"unknown ticket {key!r}")
    return dict(row)


def report(row, now):
    result = dict(row)
    if result["state"] == "active" and result["expires_at"] <= now:
        result["state"] = "expired"
    for field in ("claimed_at", "expires_at"):
        if result[field] is not None:
            result[field] = utc(result[field])
    return result


def event(db, row, now, action, owner, note):
    db.execute("INSERT INTO events(ticket, at, action, owner, epoch, note) VALUES (?, ?, ?, ?, ?, ?)",
               (row["id"], now, action, owner, row["epoch"], note))


def limit(db):
    # Read-only resume also works on a ledger from before focused windows.
    if not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='focus_limits'").fetchone():
        return None
    return db.execute("""SELECT * FROM focus_limits
        WHERE id=(SELECT id FROM research_windows ORDER BY rowid DESC LIMIT 1)""").fetchone()


def stop(db, run_id, now, owner, reason, evidence):
    db.execute("""UPDATE focus_limits SET stopped_at=?, reason=?, evidence=?, reporter=?
                  WHERE id=? AND stopped_at IS NULL""", (now, reason, evidence, owner, run_id))
    for row in db.execute("SELECT * FROM tickets WHERE state IN ('active','open')").fetchall():
        event(db, row, now, "park", row["owner"], f"{run_id} {reason}: {evidence}")
    db.execute("""UPDATE tickets SET state='parked', expires_at=NULL
                  WHERE state IN ('active','open')""")


def window(db, now):
    row = db.execute("SELECT * FROM research_windows ORDER BY rowid DESC LIMIT 1").fetchone()
    counts = dict(db.execute("SELECT state, count(*) FROM tickets GROUP BY state"))
    pending = counts.get("open", 0) + counts.get("active", 0)
    if row is None:
        return {"status": "unconfigured", "outstanding": pending}
    status = "accepting"
    if now >= row["closes_at"]:
        status = "draining" if pending else "finished"
    result = {"id": row["id"], "status": status, "opens_at": utc(row["opened_at"]),
              "closes_at": utc(row["closes_at"]), "outstanding": pending}
    focus = limit(db)
    if focus:
        result.update(focus_end=utc(focus["ends_at"]), supervisor=focus["supervisor"])
        if focus["stopped_at"] is not None:
            owners = [r[0] for r in db.execute(
                "SELECT DISTINCT owner FROM events WHERE at=? AND action='park' AND owner IS NOT NULL "
                "AND substr(note,1,?)=? ORDER BY owner",
                (focus["stopped_at"], len(row["id"])+1, row["id"]+" "))]
            result.update(status="finished", stop=dict(at=utc(focus["stopped_at"]), reason=focus["reason"],
                                                      evidence=focus["evidence"], reporter=focus["reporter"],
                                                      owners=owners))
    return result


def recovery(db, owner, now):
    """Bounded read from the existing ledger. Never infer a claim from an old handoff."""
    if not owner or not owner.strip():
        raise ValueError("resume requires the original full --owner")
    row = db.execute(
        """SELECT * FROM tickets WHERE state='active' AND owner=?
           ORDER BY expires_at DESC LIMIT 1""", (owner,)
    ).fetchone()
    if row is None:
        raise ValueError("no current assignment for this owner, check the live board")
    current = report(row, now)
    notes = db.execute(
        """SELECT seq, at, note FROM events WHERE ticket=? AND epoch=? AND owner=?
           AND action='checkpoint' ORDER BY seq DESC LIMIT 3""",
        (row["id"], row["epoch"], owner),
    ).fetchall()
    last = notes[0]["at"] if notes else row["claimed_at"]

    def concise(note):
        if len(note) <= 960:
            return note
        return note[:450] + " … [see show for full entry] … " + note[-470:]

    # claim leaves the previous handoff intact until the first new checkpoint
    previous = current.pop("handoff")
    if not notes and previous:
        current["inherited_note"] = concise(previous)
    current.update(utc=utc(now), window=window(db, now),
                   current_epoch_notes=[dict(seq=x["seq"], at=utc(x["at"]), note=concise(x["note"]))
                                        for x in reversed(notes)])
    if current["state"] == "expired":
        current["instruction"] = "Stop edits. Confirm ownership and reclaim if available before proceeding."
    else:
        current["checkpoint_due_by"] = utc(last + 20 * 60)
        current["instruction"] = "Same ticket and epoch. Resume from the last verified step. This read did not renew."
    return current


def run(db, args, now):
    action = args.action
    focus = limit(db)
    if (focus and focus["stopped_at"] is None and now >= focus["ends_at"]
            and db.execute("SELECT 1 FROM tickets WHERE state IN ('open','active') LIMIT 1").fetchone()):
        if action == "resume":
            raise ValueError("research deadline reached; stop now")
        stop(db, focus["id"], focus["ends_at"], "clock", "deadline", "Research time elapsed")
        focus = limit(db)
    if action == "halt":
        if not focus or args.id != focus["id"]:
            raise ValueError("wrong focused window")
        if args.owner != focus["supervisor"]:
            if args.reason == "exhausted" or not db.execute(
                "SELECT 1 FROM tickets WHERE state='active' AND owner=? AND expires_at>?",
                (args.owner, now),
            ).fetchone():
                raise ValueError("only the supervisor may retire the route; proof alerts need a live owner")
        if focus["stopped_at"] is None:
            stop(db, args.id, now, args.owner, args.reason, args.evidence)
        return window(db, now)
    if focus and focus["stopped_at"] is not None and action not in ("list", "show", "window", "start-window"):
        raise ValueError("STOP: " + focus["reason"] + " — " + focus["evidence"])
    if focus and action == "add" and args.owner != focus["supervisor"]:
        raise ValueError("only the supervisor may issue focused tasks")
    if action == "resume":
        return recovery(db, args.owner, now)
    if action == "window":
        return window(db, now)
    if action == "extend-window":
        current = db.execute("SELECT id, closes_at FROM research_windows ORDER BY rowid DESC LIMIT 1").fetchone()
        if current is None or current["id"] != args.id:
            raise ValueError("the specified run is not the current window")
        until = datetime.fromisoformat(args.until.replace("Z", "+00:00"))
        if until.utcoffset() is None or until.microsecond:
            raise ValueError("supply a whole-second ISO 8601 cutoff with a UTC offset")
        deadline = int(until.timestamp())
        if deadline == current["closes_at"]:
            return window(db, now)
        if now >= current["closes_at"] or deadline < current["closes_at"]:
            raise ValueError("only an open admission window can be extended to a later cutoff")
        db.execute("UPDATE research_windows SET closes_at=? WHERE id=?", (deadline, args.id))
        return window(db, now)
    if action == "start-window":
        if args.hours <= 0:
            raise ValueError("supply a positive number of hours")
        current = window(db, now)
        if current.get("id") == args.id:
            return current
        duration = getattr(args, "focus_hours", None)
        if duration is not None:
            if not args.owner or not args.fixed_cutoff or duration <= args.hours:
                raise ValueError("a focused window needs a supervisor and a later end than its fixed cutoff")
            if current["outstanding"]:
                raise ValueError("settle earlier tickets before a focused window")
        if current["status"] == "accepting":
            raise ValueError(f"window {current['id']} already admits tickets until {current['closes_at']}")
        if current["status"] == "draining" and db.execute(
            "SELECT 1 FROM fixed_cutoffs WHERE id=?", (current["id"],)
        ).fetchone():
            raise ValueError("finish the existing protected window before starting another")
        db.execute("INSERT INTO research_windows(id, opened_at, closes_at) VALUES (?, ?, ?)",
                   (args.id, now, now + args.hours * 3600))
        if args.fixed_cutoff:
            db.execute("INSERT INTO fixed_cutoffs VALUES (?)", (args.id,))
        if duration is not None:
            db.execute("INSERT INTO focus_limits(id,supervisor,ends_at) VALUES(?,?,?)",
                       (args.id, args.owner, now + duration * 3600))
        return window(db, now)
    revision = db.execute("SELECT count(*) FROM tickets").fetchone()[0]
    if action == "list":
        rows = db.execute("SELECT * FROM tickets WHERE state IN ('open','active') OR ? ORDER BY rowid", (args.all,))
        return {"catalog_revision": revision, "utc": utc(now), "tickets": [report(row, now) for row in rows]}
    if action == "show":
        result = report(ticket(db, args.id), now)
        history = db.execute("SELECT at, action, owner, epoch, note FROM events WHERE ticket=? ORDER BY seq", (args.id,))
        result["history"] = [dict(row, at=utc(row["at"])) for row in history]
        return result
    if action == "add":
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", args.id):
            raise ValueError("use a lowercase hyphenated scope slug")
        if revision != args.seen:
            raise ValueError("another ticket was added; read list --all again and compare scopes")
        if args.verifies:
            ticket(db, args.verifies)
        db.execute("INSERT INTO tickets(id, question, family, test, verifies) VALUES (?, ?, ?, ?, ?)",
                   (args.id, args.question, args.family, args.test, args.verifies))
        row = ticket(db, args.id)
        event(db, row, now, action, args.owner, "")
        return report(row, now)
    if not args.owner or not args.owner.strip():
        raise ValueError("set --owner to a stable researcher/session ID or set RESEARCHER_ID")
    if action == "claim":
        active = db.execute("SELECT * FROM tickets WHERE owner=? AND state='active' AND expires_at>?",
                            (args.owner, now)).fetchone()
        if active:
            if args.id and args.id != active["id"]:
                raise ValueError(f"you already own {active['id']}; close or release it before claiming another")
            return report(active, now)
        if args.id:
            row = ticket(db, args.id)
        else:
            row = db.execute("""SELECT * FROM tickets WHERE state='open' OR (state='active' AND expires_at<=?)
                                ORDER BY rowid LIMIT 1""", (now,)).fetchone()
            if row is None:
                raise ValueError("no available tickets; review the catalog before proposing a distinct question")
        if row["state"] == "done":
            raise ValueError("ticket already completed; see its handoff")
        if row["state"] == "parked":
            raise ValueError("parked by a stop; see its handoff")
        if row["state"] == "active" and row["expires_at"] > now:
            raise ValueError(f"claimed by {row['owner']} until {utc(row['expires_at'])}")
        key = row["id"]
        db.execute("""UPDATE tickets SET state='active', owner=?, epoch=epoch+1,
                      claimed_at=?, expires_at=? WHERE id=?""", (args.owner, now, now + LEASE_SECONDS, key))
        claimed = ticket(db, key)
        event(db, claimed, now, action, args.owner, "resumed from expiry" if row["state"] == "active" else "")
        return report(claimed, now)

    row = ticket(db, args.id)
    if (row["state"] != "active" or row["owner"] != args.owner
            or row["epoch"] != args.epoch or row["expires_at"] <= now):
        raise ValueError("lease no longer current; stop this ticket and inspect its owner and handoff")
    if action == "checkpoint":
        db.execute("UPDATE tickets SET expires_at=?, handoff=? WHERE id=?",
                   (now + LEASE_SECONDS, args.note, args.id))
    else:
        state = "done" if action == "close" else "open"
        db.execute("UPDATE tickets SET state=?, owner=NULL, expires_at=NULL, handoff=? WHERE id=?",
                   (state, args.note, args.id))
    event(db, row, now, action, args.owner, args.note)
    return report(ticket(db, args.id), now)


def main():
    args = arguments()
    path = board_path(args.repo)
    if args.action == "resume":
        with sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=15) as db:
            db.row_factory = sqlite3.Row
            db.execute("BEGIN")
            return run(db, args, int(time.time()))
    if not path.exists() and args.action in ("list", "show", "window"):
        if args.action == "window":
            return {"status": "unconfigured", "outstanding": 0}
        if args.action == "show":
            raise ValueError(f"unknown ticket {args.id!r}")
        return {"catalog_revision": 0, "utc": utc(time.time()), "tickets": []}
    path.parent.mkdir(parents=True, exist_ok=True)
    # This ledger is live process coordination, shared independently of the checked-out branch.
    try:
        with (path.parent / ".gitignore").open("x") as ignore:
            ignore.write("/.gitignore\n/tickets.sqlite3\n/tickets.sqlite3-*\n")
    except FileExistsError:
        pass
    db = sqlite3.connect(path, timeout=15)
    db.row_factory = sqlite3.Row
    try:
        db.execute("PRAGMA foreign_keys=ON")
        db.executescript(SCHEMA)
        with db:
            db.execute("BEGIN IMMEDIATE")
            result = run(db, args, int(time.time()))
        if args.action in ("claim", "checkpoint", "close", "release"):
            result["project_mandate"] = (
                "Read RESEARCHER.md and OBLIGATIONS.md. Keep the same protected investigation "
                "through renewals and routine reviews. Test the missing operation directly. "
                "Park equivalent reformulations unless they remove a specific difficulty. "
                "Report claim, remaining gap and stopping evidence. No new tickets after cutoff."
            )
        return result
    finally:
        db.close()


if __name__ == "__main__":
    try:
        print(json.dumps(main(), indent=2))
    except (ValueError, sqlite3.Error, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
