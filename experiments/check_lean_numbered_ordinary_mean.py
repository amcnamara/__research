"""Check ordinary-loss mass by clamping each printed clause and eliminating all remaining bits."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random
import re

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from checked_lean_closure import checked_lean


def restricted_mass(rows, pins, base):
    """Sum b^(number of true rows) by binary variable elimination."""
    names = {abs(v) for row in rows for v in row}
    free = names - pins.keys()
    factors = []
    for row in rows:
        scope = tuple(sorted({abs(v) for v in row} - pins.keys()))
        table = {}
        for bits in product((0, 1), repeat=len(scope)):
            word = dict(zip(scope, bits))
            word.update(pins)
            table[bits] = base if any(word[abs(v)] != (v < 0) for v in row) else 1
        factors.append((scope, table))
    while free:
        def neighborhood(i):
            return set().union(*(scope for scope, _ in factors if i in scope))

        pivot = min(free, key=lambda i: (len(neighborhood(i)), i))
        free.remove(pivot)
        touched = [(s, t) for s, t in factors if pivot in s]
        keep = [(s, t) for s, t in factors if pivot not in s]
        scope = tuple(sorted(neighborhood(pivot) - {pivot}))
        result = {}
        for bits in product((0, 1), repeat=len(scope)):
            partial = dict(zip(scope, bits))
            value = 0
            for x in (0, 1):
                partial[pivot] = x
                value += prod(t[tuple(partial[j] for j in s)] for s, t in touched)
            result[bits] = value
        factors = keep + [(scope, result)]
    return prod(table[()] for scope, table in factors)


def local_controls(decorated):
    root, last, (rows,) = print_native([(-3, 2, -1)], decorated)
    masks = literal_masks(rows)
    levels = {}
    for raw, anchor in product(range(8), range(2)):
        fixed = {i+1: (raw >> i) & 1 for i in range(3)} | {root: anchor}
        prefix = raw | (anchor << 3)
        levels[raw, anchor] = Counter(
            loss(masks, prefix | (private << root)) for private in range(1 << (last-root)))
        assert min(levels[raw, anchor]) == int(raw == 5)
    tests = marked_rows = 0
    for (raw, anchor), hist in levels.items():
        fixed = {i+1: (raw >> i) & 1 for i in range(3)} | {root: anchor}
        for base in (1, 3, 33, 92, 2**256):
            weights = {k: base**(len(rows)-k) for k in hist}
            z = sum(count*weights[k] for k, count in hist.items())
            marked = sum(k*count*weights[k] for k, count in hist.items())
            assert z == restricted_mass(rows, fixed, base)
            marked_by_row = 0
            for row in rows:
                failure = {abs(v): int(v < 0) for v in row}
                if all(i not in fixed or fixed[i] == x for i, x in failure.items()):
                    marked_by_row += restricted_mass(rows, fixed | failure, base)
                marked_rows += 1
            assert marked_by_row == marked
            floor = min(hist)
            r = sum(hist.values())-1
            if (base-1)**2 >= r+1:
                assert 0 <= marked-floor*z and (base+r)*(marked-floor*z) <= r*z
            tests += 1

    unit = {}
    for raw in range(8):
        for charge in (0, 1):
            parties = [raw ^ corner for corner in range(8) if corner.bit_count() % 2 != charge]
            for anchor in (0, 1):
                conditional = sum(Fraction(sum(j*n for j, n in levels[word, anchor].items()),
                                           sum(levels[word, anchor].values())) for word in parties)
                unit[raw, charge, anchor] = conditional/(4*len(rows))
    assert set(unit.values()) == {Fraction(1, 8)}
    return tests, marked_rows, len(unit), 16*(1 << (last-root))


def full_score(decorated):
    from check_recovering_signed_five_row_paths import canonical_rows, literal_loss, scramble
    from native_reprint_of_robust_matching_losses import reprinted_clauses
    from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift

    lift = RobustMatchingLift([(-1, -2, -3)], 13)
    source = list(reprinted_clauses(lift))
    printed, rename = scramble(source, decorated, Random(1491 + decorated))
    anchor = max(abs(t) for row in source for t in row)+1
    width = 10+3*decorated
    last = anchor+width*len(source)
    scores = []
    for index in range(3):
        names = bytearray(last+1)
        if index == 2:
            names[1:] = Random(1492 + decorated).randbytes(last)
            for j in range(1, last+1):
                names[j] &= 1
        else:
            raw = lift.encode({i: index for i in (1, 2, 3)}).to_bytes((anchor+6)//8, "little")
            for j in range(1, anchor):
                names[j] = (raw[(j-1)//8] >> ((j-1) % 8)) & 1
            names[anchor] = index
            cursor = anchor+1
            for row in source:
                previous = index
                hit = 0
                for lit in row:
                    hit |= names[abs(lit)] ^ (lit < 0)
                    names[cursor:cursor+3] = bytes((index ^ hit, 1, 1))
                    cursor += 3
                    if decorated:
                        names[cursor] = 1-previous
                        cursor += 1
                    previous = index ^ hit
                names[cursor] = 0
                cursor += 1
            assert cursor == last+1
        canonical = literal_loss(canonical_rows(source, decorated), names)
        received = {abs(rename(i)): names[i] ^ (rename(i)<0) for i in range(1, last+1)}
        assert len(received) == last and canonical == literal_loss(printed, received)
        scores.append(canonical)
    assert scores[:2] == [8, 10] and scores[2] > 10
    return len(printed), last, scores


def kernel(executable):
    names = (
        "IndependentBlockSum.moment_cons", "IndependentBlockSum.cold_block_cap",
        "IndependentBlockSum.unit_excitation_cap", "FiveRow.Thermal.private_section_count",
        "FiveRow.Thermal.numbered_private_mean", "FiveRow.SignedRename.minimum_iff",
        "FiveRow.SignedRename.marked_sums", "RobustLift.Positive.Native.indexed_source_loss",
        "RobustLift.Positive.Native.ordinary_moment_comparison", "RobustLift.Positive.Native.numbered_ordinary_mean",
        "RobustLift.Positive.Native.minimum_of_numbered_clauses",
        "RobustLift.Positive.Native.ordinary_mean_from_printed_minimum",
        "RobustLift.Positive.Native.received_sums_eq", "RobustLift.Positive.Native.received_ordinary_mean",
    )
    with checked_lean(executable, "RobustOrdinaryMean") as (version, modules, query):
        commands = "import RobustOrdinaryMean\nset_option pp.width 200\n" + "".join(
            f"#print axioms {name}\n" for name in names)
        output = query(commands)
        reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
                             output)
        assert tuple(name for name, _ in reports) == names
        for name, axioms in reports:
            used = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()}
            assert used <= {"propext", "Classical.choice", "Quot.sound"}, (name, used)
        print(version, modules, "kernel-checked modules")
        print(output.rstrip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Rebuild the proof using Lean 4.19.0 revision 6caaee842e94.")
    args = parser.parse_args()
    for decorated in (False, True):
        print("Conditional sections, marked rows, unit-activity quartets, literal words:",
              *local_controls(decorated), flush=True)
        print("Full signed print, named sites, three complete ordinary losses:",
              *full_score(decorated), flush=True)
    if args.lean:
        kernel(args.lean)
