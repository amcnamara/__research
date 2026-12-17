"""Run an interruptible calculation for one focused window. No Git writes or publication."""
import argparse
import os
from pathlib import Path
import signal
import sqlite3
import subprocess
import sys
import time

import tickets


def active(db, run_id):
    row = tickets.limit(db)
    return bool(row and row["id"] == run_id and row["stopped_at"] is None
                and time.time() < row["ends_at"])


def execute(db, run_id, command):
    if not active(db, run_id):
        return 125
    if not command:
        return 0
    task = subprocess.Popen(command, start_new_session=True)
    try:
        while active(db, run_id):
            try:
                return task.wait(timeout=1)
            except subprocess.TimeoutExpired:
                pass
        return 125
    finally:
        if task.poll() is None:
            # This calculation owns its new session. Never signal the user's shell.
            try:
                os.killpg(task.pid, signal.SIGTERM)
                try:
                    task.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    os.killpg(task.pid, signal.SIGKILL)
                    task.wait()
            except ProcessLookupError:
                task.wait()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run_id")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command[:1] == ["--"]:
        command = command[1:]
    path = tickets.board_path(Path.cwd()).resolve()
    with sqlite3.connect(path.as_uri() + "?mode=ro", uri=True, timeout=5) as ledger:
        ledger.row_factory = sqlite3.Row
        result = execute(ledger, args.run_id, command)
    if result == 125:
        print("STOP or wrong sprint. Check tickets.py window.", file=sys.stderr)
    sys.exit(result)
