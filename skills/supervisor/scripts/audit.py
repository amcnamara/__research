"""Run the existing PnP supervisor on quarter hours within one explicitly bound window."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import json
import os
from datetime import datetime, timezone
from pathlib import Path
import re
import shlex
import sqlite3
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
STATE = ROOT / "state.json"
BINDING = ROOT / "bound-window.json"
PAUSE = ROOT / "local.pnp.research-audit.plist.paused"
PUBLICATION = ROOT / "final-publication.json"
INTERVAL = 900
REPORT_TYPE = "pnp-window-final"
ORIGIN = "git@github.com:amcnamara/__research.git"


def utc_stamp(seconds):
    return datetime.fromtimestamp(seconds, timezone.utc).isoformat(timespec="seconds")


def seconds(stamp):
    value = datetime.fromisoformat(stamp.replace("Z", "+00:00"))
    if value.utcoffset() is None:
        raise ValueError("window and slot timestamps require a timezone")
    return int(value.timestamp())


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def atomic_json(path, value):
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as output:
        try:
            json.dump(value, output, indent=2)
            output.write("\n")
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            Path(output.name).unlink()
            raise
    os.replace(output.name, path)


def save_state(state):
    atomic_json(STATE, state)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True, timeout=30).strip()


def board_window(schedule):
    repo = schedule["working_directory"]
    return json.loads(subprocess.check_output(
        ["/usr/bin/python3", "skills/researcher/scripts/tickets.py", "window"],
        cwd=repo, text=True, timeout=45))


def validate_window(expected_id, window):
    if not expected_id or window.get("id") != expected_id:
        raise ValueError("board does not have the explicitly bound window")
    opens, closes = seconds(window["opens_at"]), seconds(window["closes_at"])
    if closes <= opens or type(window["outstanding"]) is not int or window["outstanding"] < 0:
        raise ValueError("invalid admission window or outstanding count")
    status = window["status"]
    if status not in ("accepting", "draining", "finished"):
        raise ValueError("unknown board window status")
    if status != "accepting" and (status == "finished") != (window["outstanding"] == 0):
        raise ValueError("inconsistent drain count")
    return opens, closes


def build_prompt(schedule, slot, status):
    minute = datetime.fromtimestamp(slot, timezone.utc).minute
    name, instructions = {
        0: (schedule["name"], schedule["instructions"]),
        15: ("P versus NP ticket reserve check", schedule["refill_instructions"]),
        30: ("P versus NP research alignment check", schedule["alignment_instructions"]),
        45: ("P versus NP ticket reserve check", schedule["refill_instructions"]),
    }[minute]
    run_id = schedule["run_id"]
    if schedule.get("focus_end"):
        special = (f"Use $supervisor for the focused {run_id} check at {utc_stamp(slot)} in "
                   f"{schedule['working_directory']}. Check tickets.py window first and skip stale runs. "
                   "Read the current SUPERVISOR.md focus instructions. Only the NP vs RP constant gap. "
                   "No benchmarks, other routes, blind tests or rebuilds. Claim the slot normally. "
                   f"Admissions through {schedule['cutoff_at']} exclusive. Research stops at "
                   f"{schedule['focus_end']} or immediately on either proof or route exhaustion. ")
        if status != "finished":
            return special + (
                "Check for a stop first. Apply the sprint stopping rule now if warranted. "
                "Otherwise check the live mathematical obstacle and send useful attacks directly. "
                "Keep all seats on this gap alone. Issue only decisive gap tasks before cutoff. "
                "Finish the slot with the focused receipt. If already stopped, record status only.")
        helper = shlex.quote(str(ROOT / "audit.py"))
        return special + (
            "Final administrative receipt only. No further research. Require finished and zero "
            "outstanding. Record the reason, checked evidence and open gaps in a short signed handback. "
            "Include parked work separately. Use the actual slot token and full signed report SHA with "
            f"/usr/bin/python3 {helper} publish-final {shlex.quote(run_id)} SLOT_TOKEN REPORT_SHA. "
            "Confirm the live result back to the launch thread.")
    title = name if status == "accepting" else "P versus NP " + ("final publication" if status == "finished" else "ticket drain check")
    header = (f"Use $supervisor for the {title} scheduled for {utc_stamp(slot)} in "
              f"{schedule['working_directory']}. This prompt belongs only to run {run_id!r}. "
              "Before doing research or routing a ticket, check the current tickets.py window. "
              "Skip if the run ID differs or the project was paused later. "
              "Claim the supplied scheduled timestamp with the normal slot helper before slot work. "
              "Use this existing research chat. Follow SUPERVISOR.md and AGENTS.md. "
              "Protect active investigations through routine checks. Use the current roster "
              "and reserve rules in SUPERVISOR.md if earlier prompts differ. ")
    if schedule.get("ends_at"):
        header += (f"The sprint ends at {schedule['ends_at']}. Skip prompts delivered after that time. "
                   "Finish the signed evaluation within the window. Preserve unresolved obligations "
                   "and report any demonstrated need for more staff or coordinators. ")
    if schedule.get("target_at"):
        header += (f"Ticket creation stops at {schedule['cutoff_at']}. The research target is "
                   f"{schedule['target_at']}. At or after target finish only in-flight work, its "
                   "verification and the signed evaluation. Never extend admissions. Protect the "
                   "same owners, including after recovery. At the target record any overrun and "
                   "the specific remaining step. No new variants. Follow the sprint brief for "
                   "blind review, stopping decisions and the three-hour comparison. ")
    if minute == 0:
        header += ("Compare OBLIGATIONS.md with the previous register revision. Separate changes "
                   "in the proof, novelty verdicts and full reduction coverage from ticket counts. "
                   "At this hourly slot run the cumulative-tree and Lean-search rebuild and check "
                   "for the supplied UTC slot, commit its dated receipt and any new manifest, and "
                   "verify the publication against live origin/main as directed by SUPERVISOR.md. "
                   "After cutoff this applies to completed or already-issued results only. ")
    if status == "finished":
        helper = shlex.quote(str(ROOT / "audit.py"))
        return header + (
            "This is the final closeout regardless of the quarter-hour slot kind. Require status finished "
            "and zero outstanding. Compare obligations with the opening baseline, account for protected "
            "time and pending reviews, reconcile all issued handbacks and tested limits, commit the final "
            "project report, then run the following host helper with the actual slot token and full report "
            f"commit SHA: /usr/bin/python3 {helper} publish-final {shlex.quote(run_id)} SLOT_TOKEN REPORT_SHA. "
            "The helper fast-forwards canonical main, verifies the live GitHub ref, records the proof and "
            "finishes the slot. Report its receipt here. If blocked, preserve the exact blocker and leave "
            "final publication pending. A queue acknowledgement is insufficient.")
    drain = ("If admissions have closed, supervise only already-issued work, including claims on "
             "existing outstanding tickets, handbacks and publication. Do not add tickets. Once the "
             "board reports finished, leave final publication to the designated closeout prompt. "
             "Record this slot's drain outcome in its normal lease receipt.")
    if status == "draining":
        return header + drain
    return header + "While the board reports accepting, follow the ordinary slot procedure. " + instructions + " " + drain


def queue_run(schedule, slot, status):
    if schedule.get("ends_at") and time.time() >= seconds(schedule["ends_at"]):
        raise RuntimeError("dispatch deadline reached")
    result = subprocess.run(
        [schedule["codex"], "queue", "--thread", schedule["thread_id"], "--cd",
         schedule["working_directory"], "--resume", "--message", build_prompt(schedule, slot, status)],
        cwd=schedule["working_directory"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, timeout=90)
    if result.returncode:
        raise RuntimeError(result.stdout.strip() or f"Codex exited {result.returncode}")
    return result.stdout.strip()[:500]


def verified_fields(receipt, run_id):
    try:
        raw = (receipt or "").lstrip()
        item, end = json.JSONDecoder().raw_decode(raw)
        suffix = raw[end:]
        if suffix.strip() and not suffix.startswith(" | Lean search "):
            return None
    except (TypeError, ValueError):
        return None
    if not isinstance(item, dict) or item.get("type") != REPORT_TYPE or item.get("run_id") != run_id:
        return None
    if not all(isinstance(item.get(k), str) and re.fullmatch("[0-9a-f]{40}", item[k]) for k in ("report_sha", "remote_sha")):
        return None
    return item


def slot_info(schedule, slot):
    repo = schedule["working_directory"]
    db_path = Path(git(repo, "rev-parse", "--path-format=absolute", "--git-common-dir")) / "research-supervisor.sqlite3"
    if not db_path.is_file():
        return None
    stamp = utc_stamp(slot).replace("+00:00", "Z")
    with sqlite3.connect(db_path.as_uri() + "?mode=ro", uri=True, timeout=5) as db:
        exact = db.execute("SELECT receipt,expires FROM audits WHERE slot=?", (stamp,)).fetchone()
        if exact and exact[0]:
            fields = verified_fields(exact[0], schedule["run_id"])
            if fields:
                proof = read_json(PUBLICATION) if PUBLICATION.is_file() else None
                if fields != proof or fields.get("slot") != stamp:
                    return {"receipt": "unverified final record", "expires": None}
            return {"receipt": exact[0], "expires": None}
        # Use the same supersession relation as the supervisor's ordinary timestamp claim.
        minute = stamp[14:16]
        superseded = db.execute(
            "SELECT 1 FROM audits WHERE slot>? AND receipt IS NOT NULL AND "
            "(substr(slot,15,2)='00' OR (?='30' AND substr(slot,15,2)='30') OR "
            "(? IN ('15','45') AND substr(slot,15,2) IN ('15','45'))) LIMIT 1",
            (stamp, minute, minute)).fetchone()
        if superseded:
            return {"receipt": "superseded", "expires": None}
        return {"receipt": None, "expires": exact[1]} if exact else None


def focused_close(schedule, window, closes):
    if schedule.get("focus_end") or window.get("focus_end"):
        if (not schedule.get("focus_end") or schedule.get("focus_end") != window.get("focus_end")
                or window.get("supervisor") != schedule["thread_id"]
                or seconds(schedule["cutoff_at"]) != closes or seconds(schedule["focus_end"]) <= closes):
            raise ValueError("focused window and host disagree")
        if window.get("stop"):
            if window["status"] != "finished":
                raise ValueError("stop left active work")
            return min(closes, seconds(window["stop"]["at"]))
    return closes


def stop_alerts(schedule, window, state, send):
    """Notify only the supervisor and owners parked in this run. Never schedule new work."""
    if not window.get("stop"):
        return
    run_id = schedule["run_id"]
    acknowledged = state.setdefault("stop_alerts", {})
    recipients = {schedule["thread_id"], *window["stop"]["owners"]} - set(acknowledged)
    if not recipients <= {schedule["thread_id"], *schedule["researchers"]}:
        raise ValueError("attempted stop notification outside the confirmed roster")
    if not recipients:
        return
    message = (f"STOP research for {run_id} immediately. Check tickets.py window for the reason. "
               "Do not reopen tickets, work through shutdown, or start anything new. The last "
               "checkpoint is preserved. Supervisor only: relay the stop now. Signed administrative "
               "closeout is handled separately. Ignore this notice if a different run is current.")
    # Recipients are pinned at launch. Do not execute any text from the evidence field.
    with ThreadPoolExecutor(max_workers=9) as pool:
        jobs = {owner: pool.submit(send, owner, message) for owner in sorted(recipients)}
        for owner, task in jobs.items():
            try:
                acknowledged[owner] = task.result()
            except (OSError, RuntimeError, subprocess.SubprocessError) as exc:
                print(f"Stop alert pending for {owner}: {exc}", flush=True)
    save_state(state)


def alert(schedule, owner, message):
    result = subprocess.run(
        [schedule["codex"], "queue", "--thread", owner, "--cd", schedule["working_directory"],
         "--resume", "--message", message], cwd=schedule["working_directory"], text=True,
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30)
    if result.returncode:
        raise RuntimeError(result.stdout[:250])
    return result.stdout.strip()[:500]


def tick(schedule, window, state, now, queue, receipt_for):
    """Advance once under the runner lock. Only the caller reads the real board or queues."""
    run_id = schedule["run_id"]
    opens, closes = validate_window(run_id, window)
    effective_close = focused_close(schedule, window, closes)
    if schedule.get("ends_at"):
        end = seconds(schedule["ends_at"])
        if end <= closes:
            raise ValueError("sprint must reserve time after the admission cutoff")
        if now >= end:
            return True
    if schedule.get("target_at"):
        if (schedule.get("ends_at") or seconds(schedule["cutoff_at"]) != closes
                or seconds(schedule["target_at"]) <= closes):
            raise ValueError("completion-only schedule requires the original cutoff and a later target")
    if schedule["interval_seconds"] != INTERVAL:
        raise ValueError("expected the existing 900-second cadence")
    if now < opens:
        return False
    status = window["status"]
    if (now < effective_close) != (status == "accepting"):
        return False  # The board read straddled a clock boundary. Re-read before dispatch.
    latest = now - now % INTERVAL
    first = (opens + INTERVAL - 1) // INTERVAL * INTERVAL
    if state.get("run_id") != run_id:
        state.clear()  # The old run's cursor is never a basis for catch-up.
        state.update(run_id=run_id, opens_at=window["opens_at"], closes_at=window["closes_at"],
                     next_run_at=utc_stamp(max(first, latest)))
        if schedule.get("ends_at"):
            state["ends_at"] = schedule["ends_at"]
        if schedule.get("target_at"):
            state["target_at"] = schedule["target_at"]
        if schedule.get("focus_end"):
            state["focus_end"] = schedule["focus_end"]
        save_state(state)
    previous_close = seconds(state["closes_at"])
    if seconds(state["opens_at"]) != opens or closes < previous_close:
        raise ValueError("the bound run's start moved or its cutoff was shortened")
    if closes > previous_close:
        if state.get("final_slot") or state.get("completed"):
            raise ValueError("the bound run already entered final publication")
        state["closes_at"] = window["closes_at"]
        save_state(state)
    if state.get("completed"):
        return True
    final_slot = state.get("final_slot")
    final_record = receipt_for(seconds(final_slot)) if final_slot and status == "finished" else None
    if final_record:
        proof = verified_fields(final_record.get("receipt"), run_id)
        if proof:
            state["completed"] = proof
            save_state(state)
            return True
        if (final_record.get("expires") or 0) > now:
            return False
    due = max(first, seconds(state["next_run_at"]))
    if due > latest:
        return False
    if status != "accepting" and latest < effective_close:
        return False  # Wait for the first actual UTC slot after admissions close.
    slot = latest
    if status == "finished":
        if final_slot and not (final_record and final_record.get("receipt")):
            slot = seconds(final_slot)  # Reuse the unfinished final lease on redelivery.
        state["final_slot"] = utc_stamp(slot)
        save_state(state)
    elif status == "accepting":
        # Preserve the previous wake-up priority within this run.
        hour = latest - latest % 3600
        if due <= hour:
            slot = hour
        elif due <= hour + 1800 <= latest:
            slot = hour + 1800
    queued = queue(slot, status)
    next_due = (latest if status == "finished" else slot) + INTERVAL
    state.update(last_queued_slot=utc_stamp(slot), last_queued_at=utc_stamp(now),
                 next_run_at=utc_stamp(next_due), queue_receipt=queued)
    state.pop("delivery_error", None)
    save_state(state)
    return False


def bound_schedule():
    schedule = read_json(ROOT / "schedule.json")
    binding = read_json(BINDING)
    schedule["run_id"] = binding["run_id"]
    if "ends_at" in binding:
        schedule["ends_at"] = binding["ends_at"]
    if "target_at" in binding:
        if "ends_at" in schedule:
            raise ValueError("cannot combine a soft target with a hard stop")
        schedule.update(target_at=binding["target_at"], cutoff_at=binding["cutoff_at"])
    if "focus_end" in binding:
        if "ends_at" in binding or "target_at" in binding:
            raise ValueError("conflicting research deadlines")
        schedule.update(focus_end=binding["focus_end"], cutoff_at=binding["cutoff_at"],
                        researchers=binding["researchers"])
    return schedule


def wait_for_stop(schedule, delay):
    """Check a single read-only row while sleeping between regular board updates."""
    path = Path(schedule["working_directory"]) / ".tasks/research/tickets.sqlite3"
    until = min(time.time() + delay, seconds(schedule["focus_end"]))
    try:
        db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True, timeout=1)
        try:
            while time.time() < until:
                row = db.execute("SELECT stopped_at FROM focus_limits WHERE id=?",
                                 (schedule["run_id"],)).fetchone()
                if not row or row[0] is not None:
                    return
                time.sleep(max(0, min(1, until - time.time())))
        finally:
            db.close()
    except sqlite3.Error:
        time.sleep(1)


def supervise():
    if PAUSE.exists() or not BINDING.is_file():
        return
    schedule = bound_schedule()
    with (ROOT / "runner.lock").open("a+") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return
        lock.seek(0)
        lock.truncate()
        lock.write(str(os.getpid()) + "\n")
        lock.flush()
        state = read_json(STATE) if STATE.is_file() else {}
        while not PAUSE.exists() and BINDING.is_file():
            if read_json(BINDING)["run_id"] != schedule["run_id"]:
                return
            if state.get("run_id") == schedule["run_id"] and state.get("completed"):
                return
            if schedule.get("ends_at") and time.time() >= seconds(schedule["ends_at"]):
                if state.get("run_id") == schedule["run_id"]:
                    state["dispatch_stopped_at"] = utc_stamp(int(time.time()))
                    save_state(state)
                return
            try:
                window = board_window(schedule)
                if PAUSE.exists():
                    return
                if (schedule.get("focus_end") and window.get("stop")
                        and state.get("run_id") == schedule["run_id"]):
                    _, cutoff = validate_window(schedule["run_id"], window)
                    focused_close(schedule, window, cutoff)
                    stop_alerts(schedule, window, state, lambda who, msg: alert(schedule, who, msg))
                done = tick(schedule, window, state, int(time.time()),
                            lambda s, phase: queue_run(schedule, s, phase),
                            lambda s: slot_info(schedule, s))
                if schedule.get("focus_end") and window.get("stop") and "stop_alerts" not in state:
                    stop_alerts(schedule, window, state, lambda who, msg: alert(schedule, who, msg))
                if done:
                    return
            except (OSError, RuntimeError, ValueError, KeyError, sqlite3.Error, subprocess.SubprocessError) as exc:
                error = f"{type(exc).__name__}: {str(exc)[:350]}"
                if state.get("delivery_error") != error:
                    print(f"{utc_stamp(time.time())} {error}", flush=True)
                    state["delivery_error"] = error
                    save_state(state)
                time.sleep(30)
                continue
            due_in = seconds(state["next_run_at"]) - int(time.time()) if state.get("next_run_at") else 30
            delay = min(30, due_in) if due_in > 0 else 20
            if schedule.get("focus_end") and window["status"] != "finished":
                wait_for_stop(schedule, delay)
            else:
                time.sleep(delay)


def binding_matches(run_id):
    if PAUSE.exists() or not BINDING.is_file() or read_json(BINDING).get("run_id") != run_id:
        raise ValueError("run is paused or the host binding differs")


def publish_final(run_id, token, report_sha):
    binding_matches(run_id)
    schedule = bound_schedule()
    repo = schedule["working_directory"]
    state = read_json(STATE)
    if state.get("run_id") != run_id or not state.get("final_slot"):
        raise ValueError("no final slot for this run")
    stamp = state["final_slot"].replace("+00:00", "Z")
    window = board_window(schedule)
    _, closes = validate_window(run_id, window)
    closes = focused_close(schedule, window, closes)
    if window["status"] != "finished" or window["outstanding"] or seconds(stamp) < closes:
        raise ValueError("final publication requires a post-cutoff slot and a drained board")
    db_path = Path(git(repo, "rev-parse", "--path-format=absolute", "--git-common-dir")) / "research-supervisor.sqlite3"
    with sqlite3.connect(db_path.as_uri() + "?mode=ro", uri=True, timeout=5) as db:
        owned = db.execute("SELECT 1 FROM audits WHERE slot=? AND token=? AND expires>?",
                           (stamp, token, int(time.time()))).fetchone()
    if not owned:
        raise ValueError("final lease is missing, expired or held by another owner")
    if not re.fullmatch("[0-9a-f]{40}", report_sha):
        raise ValueError("supply the full final report commit SHA")
    remotes = git(repo, "remote", "-v")
    upstreams = git(repo, "config", "--local", "--get-regexp", r"^(remote\.|branch\.)")
    if (git(repo, "rev-parse", "--show-toplevel") != repo or git(repo, "branch", "--show-current") != "main"
            or git(repo, "remote", "get-url", "--all", "origin") != ORIGIN or git(repo, "remote", "get-url", "--push", "--all", "origin") != ORIGIN
            or git(repo, "rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{upstream}") != "origin/main"):
        raise ValueError("unexpected checkout, branch, origin or upstream")
    git(repo, "verify-commit", report_sha)
    git(repo, "merge-base", "--is-ancestor", report_sha, "refs/heads/main")
    binding_matches(run_id)
    proof = publish_and_read_main(repo)
    if remotes != git(repo, "remote", "-v") or upstreams != git(repo, "config", "--local", "--get-regexp", r"^(remote\.|branch\.)"):
        raise ValueError("Git remote or upstream changed during final publication")
    binding_matches(run_id)
    if board_window(schedule) != window:
        raise ValueError("board changed during publication")
    record = dict(type=REPORT_TYPE, run_id=run_id, slot=stamp, report_sha=report_sha, remote_sha=proof)
    atomic_json(PUBLICATION, record)
    result = subprocess.check_output(
        ["/usr/bin/python3", "skills/supervisor/scripts/audit_slot.py", "finish", token,
         json.dumps(record, separators=(",", ":"))], cwd=repo, text=True, timeout=30)
    completion = json.loads(result)
    if completion.get("status") != "completed" or completion.get("slot") != stamp:
        raise ValueError("final audit receipt differs from the requested slot")
    print(result.strip())


def publish_and_read_main(repo):
    # Process-only HTTPS transport to the configured canonical remote. Retain ordinary
    # system credentials when the caller has no process token. Never persist the token.
    local = git(repo, "rev-parse", "refs/heads/main")
    args = ["git", "-C", str(repo), "-c", "http.followRedirects=false", "-c",
            "url.https://github.com/amcnamara/__research.git.insteadOf=" + ORIGIN]
    with tempfile.TemporaryDirectory(prefix="pnp-final-publish-") as scratch:
        env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
        if env.get("GITHUB_TOKEN"):
            helper = Path(scratch) / "askpass"
            helper.write_text('#!/bin/sh\ncase "$1" in\n*Username*) echo x-access-token ;;\n'
                              '*Password*) printenv GITHUB_TOKEN ;;\n*) exit 1 ;;\nesac\n')
            helper.chmod(0o700)
            env["GIT_ASKPASS"] = str(helper)
            args += ["-c", "credential.helper="]
        for command in (["push", "origin", "refs/heads/main:refs/heads/main"],
                        ["ls-remote", "--exit-code", "origin", "refs/heads/main"]):
            result = subprocess.run(args + command, capture_output=True, text=True, env=env, timeout=90)
            if result.returncode and "could not resolve host" in result.stderr.lower():
                # Same TLS name, certificate verification, remote and refspec as above.
                args += ["-c", "http.curloptResolve=github.com:443:140.82.112.4"]
                result = subprocess.run(args + command, capture_output=True, text=True, env=env, timeout=90)
            if result.returncode:
                raise RuntimeError(result.stderr.strip() or "canonical Git transport failed")
        if result.stdout.split() != [local, "refs/heads/main"] or git(repo, "rev-parse", "HEAD") != local:
            raise ValueError("local and live canonical main changed during final publication")
    return local


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="action")
    publish = sub.add_parser("publish-final")
    publish.add_argument("run_id")
    publish.add_argument("token")
    publish.add_argument("report_sha")
    args = parser.parse_args()
    if args.action == "publish-final":
        publish_final(args.run_id, args.token, args.report_sha)
    else:
        supervise()
