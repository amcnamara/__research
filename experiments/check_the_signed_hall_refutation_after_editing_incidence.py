"""Challenge the printed Hall certificates on their actual signed clauses."""

import json
import subprocess
import sys
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_public_hall_proofs_on_a_connected_proper_cut import (
    connected,
    disconnected,
    sample,
)
from compiling_a_hall_refutation_from_public_signed_choices import compile_hall
from matching_the_affine_syndromes_of_hidden_choice_blocks import read
from replay_a_printed_cubic_extension_trace import verify

import reading_which_changes_preserve_a_signed_hall_refutation as audit


def isolated(rows, edits):
    result = compile_hall(rows)
    assert result
    trace, info = result
    # A new process receives the two JSON values. No optimizer, parser,
    # chart, witness, side tables or producer report is used there.
    with TemporaryDirectory() as d:
        src, dst = Path(d) / "clauses.json", Path(d) / "proof.json"
        src.write_text(json.dumps(rows))
        blob = json.dumps(trace, separators=(",", ":"))
        dst.write_text(blob)
        cmd = [sys.executable, "-I", "-B", audit.__file__, str(src), str(dst)]
        if edits:
            cmd.append("--edits")
        check = json.loads(subprocess.check_output(cmd, cwd=d))
        trace = json.loads(dst.read_text())
    stat = check["stats"] if edits else check
    assert stat[4] == (info["cut"][1] - 1).bit_length()
    assert stat[6] <= info["all_operations"]
    print("original", stat, len(blob), flush=True)
    return trace, check, len(blob)


def controls(rows, tr, expect):
    why = None
    for checker in (audit.replay, verify):
        try:
            checker(rows, tr)
        except ValueError as exc:
            assert not expect
            if checker is audit.replay:
                why = exc.args[0]
        else:
            assert expect
    return why


def names(rows):
    return {abs(x) for row in rows for x in row}


def witness(rows, tr):
    assert compile_hall(rows) is None
    status, answer, _ = read(rows)
    assert status == "verified" and all(
        any(bool(answer[abs(i)]) == (i > 0) for i in row) for row in rows
    )
    # Exhibit the extension to each gate. The old pad need not be pinned.
    word = [0] + [answer[a] for a in sorted(names(rows))]

    def literal(i):
        return word[abs(i)] ^ (i < 0)

    for op, x, y, z in tr["gates"]:
        a, b = literal(x), literal(y)
        assert z == len(word)
        if op == "xor":
            word.append(a ^ b)
            assert (a + b + word[z]) % 2 == 0
        else:
            word.append(a * b)
            assert not a or not b or word[z]
            assert all(t or not word[z] or literal(tr["pad"]) for t in (a, b))
    return controls(rows, tr, False)


def flipped(rows, mask):
    return [tuple(-x if abs(x) in mask else x for x in r) for r in rows]


def change_first(rows, i, incidence):
    out = list(rows)
    x, y, z = out[i]
    value = next(t for t in sorted(names(rows)) if t not in {abs(x), abs(y), abs(z)})
    out[i] = (value if incidence else -x, y, z)
    return out


def check(sign):
    rows = connected(sign, False)
    tr, reply, size = isolated(rows, True)
    controls(rows, tr, True)
    st = reply["stats"]
    assert st[:5] == [4529, 1162, 818, 1384, 2] and st[-1] == 3
    assert Counter(g[0] for g in tr["gates"]) == {"xor": 152, "and": 70}
    assert (*st[5:7], size) == ((2555, 16324, 215918), (2549, 16295, 215541))[sign]
    assert min(Counter(abs(x) for r in rows for x in r).values()) == 7
    assert reply["touched"] == 4528
    assert reply["degree2"] == [75, 75] and reply["degree3"] == [132, 132]
    deleted = set(reply["free3"])
    corners = set(reply["free2"]) - deleted
    assert len(deleted) == 29 and len(corners) == 14 and len(reply["free2"]) == 43
    assert reply["drop"] == [4441, 4500, 4500] and set(reply["drop_free"]) == deleted
    assert reply["polarity"] == [6175, 491 + 10 * sign, 502, 122, 122, 0]
    fixed = set(reply["fixed"])
    free = names(rows) - fixed
    assert len(fixed) == 122 and len(free) == 1040
    controls(flipped(rows, free), tr, True)
    controls(flipped(rows, free | {min(fixed)}), tr, False)
    print(
        "edits",
        sign,
        reply["degree2"],
        reply["degree3"],
        reply["drop"],
        reply["polarity"],
    )

    # The exact condition for a toggle of any subset of the eight occurrences.
    slots, early, every = audit.occurrence_rows(rows, st, tr, 675)
    assert len(slots) == 8 and len(early) == len(every) == 7
    assert [
        v for v in range(256) if all(not (v & w).bit_count() % 2 for w in every)
    ] == [0, 255]
    all_eight = flipped(rows, {675})
    controls(all_eight, tr, True)
    sibling = connected(sign, True)
    changes = {
        i
        for i, (x, y) in enumerate(zip(rows, sibling, strict=True))
        if tuple(x) != tuple(y)
    }
    assert changes == {403, 1104, 1465, 3986}
    assert all(tuple(sibling[i]) == all_eight[i] for i in changes)
    failure = witness(sibling, tr)
    assert failure == ("degree", 2550 - 6 * sign, 9278 - 6 * sign)
    assert witness(flipped(sibling, {675}), tr)[0] == "degree"

    # This one incidence change alters what can be matched. Raw labels and
    # clause count still agree, so stale name/gate counts cannot catch it.
    changed = sample(
        sign, [(0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (4, 1), (4, 5)], range(4)
    )
    assert len(rows) == len(changed) and names(rows) == names(changed)
    change_fail = witness(changed, tr)
    assert change_fail == ("degree", 2, 6732)
    print("proper changes", sign, slots, failure, change_fail)

    # One edit in each of the three classes, tested both ways.
    for j in (
        min(deleted),
        min(corners),
        min(set(range(len(rows))) - deleted - corners),
    ):
        for inc in (True, False):
            controls(
                change_first(rows, j, inc),
                tr,
                j in deleted or (not inc and j in corners),
            )

    # Every variable still has an occurrence. No need to rename gates.
    trimmed = audit.drop(tr, len(rows), deleted)
    for reverse in (False, True):
        core = [
            tuple(-x for x in row) if reverse and i in corners else row
            for i, row in enumerate(rows)
            if i not in deleted
        ]
        assert names(core) == names(rows) and len(core) == 4500
        assert read(core)[0] == "outside" and compile_hall(core) is None
        controls(core, trimmed, True)
        assert list(audit.replay(core, trimmed)) == [4500, *st[1:]]
    # For the reduced file a further originally essential slot cannot vanish.
    more = deleted | {min(set(range(len(rows))) - deleted)}
    short = [row for i, row in enumerate(rows) if i not in more]
    assert names(short) == names(rows)
    controls(short, audit.drop(tr, len(rows), more), False)
    print("removed", sign, len(deleted), "further sign edits", len(corners), flush=True)

    for larger in (connected(sign, False, True), disconnected(sign, False, 2, True)):
        assert len(larger) in (4541, 8656)
        proof, report, _ = isolated(larger, False)
        assert report[-1] == 3
        controls(larger, proof, True)
    return fixed, deleted, corners


if __name__ == "__main__":
    assert check(0) == check(1)
