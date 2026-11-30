"""Replay a numbered SAT selector on a clauses-only pipe and audit its literal costs."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import lcm
from pathlib import Path
from random import Random
import subprocess
import sys


def clause_stream(rows):
    return "".join(f"{a} {b} {c}\n" for a, b, c in rows).encode("ascii")


def parse_clauses(stream):
    rows = [tuple(map(int, line.split())) for line in stream.splitlines()]
    if not rows or any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row for row in rows):
        raise ValueError("expected a numbered stream of proper signed ternaries")
    return rows


def reader():
    # This process receives only three signed decimal integers per row.
    from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair

    rows = parse_clauses(sys.stdin.buffer.read())
    result = verified_ordered_cut_pair(rows)
    names = sorted({abs(v) for row in rows for v in row})
    words = []
    for word in result.words:
        if word.keys() != set(names):
            raise ValueError("selector omitted or added a named bit")
        words.append("".join(str(word[v]) for v in names))
    json.dump([result.method, result.block_length, result.measured_errors, result.costs, words], sys.stdout)


def failed_rows(rows, word):
    """One-based failure addresses in the received order, using signed set membership."""
    true_literals = {v if b else -v for v, b in word.items()}
    return tuple(i for i, (a, b, c) in enumerate(rows, 1)
                 if a not in true_literals and b not in true_literals and c not in true_literals)


def private_slots(rows):
    """Find source literals via the once-used helpers, directly in the shuffled input."""
    occurrences = Counter(abs(v) for row in rows for v in row)
    helpers = {v for v, n in occurrences.items() if n == 1}
    ordinary, rem = divmod(len(helpers), 3)
    assert ordinary and not rem and len(rows) in (19 * ordinary, 25 * ordinary)
    step = 4 if len(rows) == 25 * ordinary else 3
    stride = 3 * step + 1
    anchor = max(occurrences) - stride * ordinary
    slots = []
    for address, row in enumerate(rows, 1):
        for h in row:
            if h in helpers:
                assert h - 1 in row and h > anchor
                (lit,) = (v for v in row if abs(v) < anchor)
                slots.append((h, lit, address))
    slots.sort()
    assert len(slots) == 3 * ordinary
    for i, (h, _, _) in enumerate(slots):
        j, k = divmod(i, 3)
        assert h == anchor + j * stride + k * step + 3
    return slots


def audit_returned_word(rows, word, slots):
    before = failed_rows(rows, word)
    strict_limit = (3 * (len(slots) // 3) - 1) // 32
    transitions, false_occurrences = [], []
    for i in range(0, len(slots), 3):
        first_true = True
        for h, lit, address in slots[i:i+3]:
            assert word[h] == word[h - 1] == 1
            if word[abs(lit)] == (lit > 0):
                if first_true:
                    transitions.append(h - 1)
                    first_true = False
            else:
                false_occurrences.append((h, address))
    assert len(transitions) == len(slots) // 3 - len(before)
    damaged = word.copy()
    right = transitions[0]
    damaged[right] = 0
    wrong = failed_rows(rows, damaged)
    right_new = set(wrong).difference(before)
    assert len(wrong) == len(before) + 1 and len(right_new) == 1

    h, helper_row = false_occurrences[0]
    damaged = word.copy()
    damaged[h] = 0
    assert failed_rows(rows, damaged) == before
    damaged[h] = 1
    damaged[h - 1] = 0
    assert failed_rows(rows, damaged) == before
    damaged[h] = 0
    assert failed_rows(rows, damaged) == tuple(sorted((*before, helper_row)))

    # Each first-true occurrence has a distinct right port and a distinct native clause.
    crossing = strict_limit + 1 - len(before)
    assert 1 <= crossing <= len(transitions)
    damaged = word.copy()
    for v in transitions[:crossing-1]:
        damaged[v] = 0
    assert len(failed_rows(rows, damaged)) == strict_limit
    damaged[transitions[crossing - 1]] = 0
    assert len(failed_rows(rows, damaged)) == strict_limit + 1
    return {"failed_rows": before, "first_true": len(transitions), "false_literals": len(false_occurrences),
            "right_bit": right, "added_row": right_new.pop(), "once_used_bit": h, "once_used_row": helper_row,
            "edits_to_reject": crossing, "largest_passing_integer": strict_limit}


def held_out_prints():
    # Producer-only choices match the signed 12d28ca9 script, including literal rotations.
    from check_sat_loss_at_five_row_junctions import print_native
    from connected_five_clause_folded_sat_fixture import numbered_rows
    from new_old_signs_on_the_connected_full_block_sat_selector import changed_old_source, chart_inventory

    inventory, weights = chart_inventory(changed_old_source(2), 13217)
    assert weights == (16, 16)
    ordinary = numbered_rows(inventory, 3)
    assert len(ordinary) == 6120
    for decorated in (False, True):
        printed = [row for packet in print_native(ordinary, decorated)[2] for row in packet]
        rng = Random(9017 + int(decorated))
        rng.shuffle(printed)
        for i, row in enumerate(printed):
            shift = rng.randrange(3)
            printed[i] = row[shift:] + row[:shift]
        yield clause_stream(printed)


def audit_prints():
    expected = {
        116280: (61540, "94178886691f9a1b3f7888c56c411879af4df0aa3bf71b44e06cf381feb8a2ab"),
        153000: (79900, "6c134c63670980c2244b03925cd2eb52023c56797f38b3bb22b2eacd1c872774"),
    }
    for data in held_out_prints():
        result = subprocess.run([sys.executable, "-B", str(Path(__file__).resolve()), "--read"],
                                input=data, stdout=subprocess.PIPE, check=True)
        method, length, measured, claimed, coded = json.loads(result.stdout)
        rows = parse_clauses(data)
        names = sorted({abs(v) for row in rows for v in row})
        digest = sha256(data).hexdigest()
        assert expected[len(rows)] == (len(names), digest)
        slots = private_slots(rows)
        receipts = []
        for bits in coded:
            assert len(bits) == len(names) and set(bits) <= {"0", "1"}
            word = dict(zip(names, map(int, bits)))
            receipts.append((sha256(bits.encode("ascii")).hexdigest(),
                             audit_returned_word(rows, word, slots)))
        assert len(receipts) == 2
        actual = [len(audit["failed_rows"]) for _, audit in receipts]
        assert (method, length, measured, actual) == ("full signed banks", 3, 90, [3, 3])
        assert claimed == actual
        print("Numbered receipt", len(rows), len(names), digest, receipts, flush=True)


def local_ground_tables():
    """Minimize actual printed private paths at all eight source truths and both anchors."""
    from check_sat_loss_at_five_row_junctions import print_native

    table = {}
    checked = 0
    for decorated in (False, True):
        anchor, last, (rows,) = print_native(((1, 2, 3),), decorated)
        masks = [(sum(1 << (v-1) for v in row if v > 0),
                  sum(1 << (-v-1) for v in row if v < 0)) for row in rows]
        private_masks = range(1 << (last - anchor))
        for truth in product((0, 1), repeat=3):
            source = sum(value << j for j, value in enumerate(truth))
            for root in (0, 1):
                fixed = source | (root << (anchor - 1))
                minimum = len(rows)
                for rest in private_masks:
                    word = fixed | (rest << anchor)
                    cost = sum(not (word & yes) and word & no == no for yes, no in masks)
                    minimum = min(minimum, cost)
                assert minimum == int(not any(truth))
                table[decorated, root, truth] = minimum
                checked += len(private_masks)
    print("Enumerated private completions", checked, "conditioned minima", len(table), flush=True)
    return table


def grouped_example(table):
    from connected_five_clause_folded_sat_fixture import marked_counts, path_inventory
    from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
    from measured_cuts_on_the_numbered_folded_sat_quotient import fit_measured_cuts
    from repeated_star_parities_in_the_signed_socket_lift import sizing

    inventory = path_inventory(4, 4096, seed=7411)
    base = sum(count for _, count in inventory)
    types = {abs(v) for frame, _ in inventory for v in frame}
    first_copies = 450
    pivots = base * first_copies
    fit = fit_measured_cuts(marked_counts(inventory, first_copies), 3 * (pivots.bit_length() - 1))
    periods = []
    for frame, weight in inventory:
        bits = [fit.word.get(abs(v), 0) ^ int(v < 0) for v in frame]
        failures = [(sum(bits[2*a:2*a+2]) + sum(bits[30+2*b:32+2*b])) % 2 == 0
                    for a in range(15) for b in range(15)]
        periods.append((weight, failures))

    full_bank_per_copy = sum(weight * sum(period) for weight, period in periods)
    assert full_bank_per_copy == 990

    def cyclic_price(copies):
        offset = 0
        counted = 0
        for weight, period in periods:
            full, extra = divmod(copies * weight, 225)
            counted += full * sum(period)
            counted += sum(period[(offset+i) % 225] for i in range(extra))
            offset = (offset + extra) % 225
        return counted

    assert all(cyclic_price(r+225) - cyclic_price(r) == full_bank_per_copy for r in range(225))
    per_copy = []
    for flip, decorated, root in product((0, 1), repeat=3):
        amount = 0
        for frame, weight in inventory:
            truths = [fit.word.get(abs(v), 0) ^ int(v < 0) ^ flip for v in frame]
            costs = []
            for pivot in (0, 1):
                value = 0
                for j in range(30):
                    truth = (pivot ^ int(j >= 15), truths[2*j], truths[2*j+1])
                    value += table[decorated, root, truth]
                costs.append(value)
            amount += weight * min(costs)
        per_copy.append(amount)
    assert per_copy == [13] * 8 and pivots == 11_063_700
    assert fit.measured_loss == 1980 and fit.cut_weight + fit.excluded_weight == 4500
    unit = lcm(DEGREE, 225)
    scale = max((base + 1)**4, 225 * (1 << 40))
    archived_copies = ((scale + unit - 1) // unit) * unit
    seen = []
    for separated in (False, True):
        copies, girth, _ = sizing(base, 2*len(types), separated=separated)
        assert copies > archived_copies and copies % DEGREE == 0
        cyclic = cyclic_price(copies)
        quartets = marked_counts(inventory, copies)
        measured = sum(weights.get(1 ^ (sum(fit.word.get(v, 0) for v in scope) % 2), 0)
                       for scope, weights in quartets.items())
        assert cyclic == measured
        seen.append((separated, girth, copies.bit_length(), (copies*13).bit_length(),
                     copies % 225, 225*cyclic - full_bank_per_copy*copies))
    print("Grouped receipt", len(inventory), base, pivots, fit.measured_loss, per_copy[0]*first_copies,
          archived_copies, "registered (separated,girth,L bits,cost bits,L mod 225,225W-990L)", seen, flush=True)


def private_flip_identity():
    from check_sat_loss_at_five_row_junctions import print_native

    checks = 0
    for decorated in (False, True):
        anchor, _, (rows,) = print_native(((1, 2, 3),), decorated)
        for truth in product((0, 1), repeat=3):
            for root in (0, 1):
                for edits in product((0, 1), repeat=6):
                    word = dict(enumerate(truth, 1))
                    word[anchor] = root
                    cursor = anchor
                    active = False
                    extra = 0
                    for j, bit in enumerate(truth):
                        previous = active
                        active |= bool(bit)
                        r, h = edits[2*j:2*j+2]
                        extra += r * int(bit and not previous) + r * h * int(not bit)
                        word[cursor+1] = root ^ int(active)
                        word[cursor+2] = 1 - r
                        word[cursor+3] = 1 - h
                        cursor += 3
                        if decorated:
                            cursor += 1
                            word[cursor] = 1 ^ root ^ int(previous)
                    word[cursor+1] = 0
                    assert len(failed_rows(rows, word)) == int(not active) + extra
                    checks += 1
    print("Local private-bit corruption identities", checks, flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--read"]:
        reader()
    elif not sys.argv[1:]:
        private_flip_identity()
        grouped_example(local_ground_tables())
        audit_prints()
    else:
        raise SystemExit("use --read to give the selector numbered ternaries on standard input")
