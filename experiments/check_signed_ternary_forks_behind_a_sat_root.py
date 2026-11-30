"""Test every forbidden ternary mask and use a separate SAT solver on each signed orbit."""

from collections import Counter
from itertools import permutations, product

from z3 import Not, sat, unsat

from check_nonlinear_edge_tables_and_named_horn_roots import exchange, table_rows
from check_three_way_head_probes_and_fresh_trit_decoding import z3_formula
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from received_ternary_forks_for_choosing_a_sat_root import fork_frame, fork_source
from ternary_edge_factors_from_signed_sat_clauses import SPECIAL_SHIFTS, matching_tables, signed_tables


def orbit(mask):
    out = set()
    for perm in permutations(range(3)):
        for shift in range(8):
            m = 0
            for x in range(8):
                y = shift ^ sum(((x >> i) & 1) << j for j, i in enumerate(perm))
                m |= ((mask >> x) & 1) << y
            out.add(m)
    return out


def all_forks():
    supported = matching_tables().keys() | SPECIAL_SHIFTS.keys()
    bad = set(range(1, 256))-supported
    orbits = set()
    table_count = conditioned = 0
    first = ((1, 2, 3), (-1, 2, -3))
    second = ((-1, -2, -3), (1, 2, 3))
    for mask in sorted(bad):
        accepted = {x for x in range(8) if mask >> x & 1}
        assert not exchange(accepted, 3)
        base, order = fork_frame(mask)
        normalized = {sum(((x ^ base) >> k & 1) << i for i, k in enumerate(order)) for x in accepted}
        assert {0, 7} <= normalized and all(not (x & 1) or x == 7 for x in normalized)
        programs = []
        for formula in (first, second):
            tables, read = fork_source(formula, mask)
            assert set(Counter(v for s in tables for v in s).values()) == {2}
            assert set(tables.values())-supported == {mask}
            assert all(len(set(s)) == 3 for s in tables)
            rows = table_rows(tables)
            assert set(Counter(tuple(map(abs, r)) for r in rows)) == set(tables)
            programs.append((rows, read))
            table_count += len(tables)
        assert [tuple(map(abs, row)) for row in programs[0][0]] == [tuple(map(abs, row)) for row in programs[1][0]]
        key = min(orbit(mask))
        if key in orbits:
            continue
        orbits.add(key)
        for formula, (rows, read) in zip((first, second), programs):
            solver, names = z3_formula(rows)
            for bits in product(range(2), repeat=3):
                pins = [names[read[i]] if bits[i-1] else Not(names[read[i]]) for i in sorted(read)]
                possible = all(any(bits[abs(v)-1] ^ (v < 0) for v in row) for row in formula)
                assert solver.check(*pins) == (sat if possible else unsat)
                conditioned += 1
    return len(bad), len(orbits), table_count, conditioned


def actual_ring_types():
    counts = signed_tables(encode(((1, 2, 3), (-1, -2, -3))).rows)
    good = matching_tables().keys() | SPECIAL_SHIFTS.keys()
    sizes = Counter()
    for mask in counts.values():
        sizes[(mask.bit_count(), mask in good)] += 1
        if mask not in good:
            fork_frame(mask)
    assert sizes == {(5, False): 8, (6, True): 8}
    return sizes


if __name__ == "__main__":
    print("All excluded signed ternary relations, cube orbits, printed factors and conditioned SAT tests", all_forks())
    print("Actual hard occurrence/filler highs and tractable link/NAE lows in a signed ring", actual_ring_types())
