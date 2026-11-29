"""All binary transitions, affine stretches and guarded query-bit substitutions."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_composed_gate_degree_in_native_resolution_proofs import log_lower
from check_partial_projection_of_multiscale_gate_names import binary_floor
from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    defining_rows, evaluate_gates, raw_names, row_failure, value,
)
from hard_restrictions_on_native_conjunction_chains import (
    restrict_poly, signal_support, signed_value, source_signals,
)
from suffix_selectors_of_binary_state_updates import (
    compiled_states, evaluate_groups, full_input_table, gate_table_value,
    selector_and_bias, suffix_groups,
)


def arbitrary_state_tables():
    stats = Counter()
    rows = [(1, -2, 3), (3, 4, -5), (5, -6, 7)]
    for mode, root, f in product(("raw", "bare", "decorated"), (0, 1), range(16)):
        initial, centers = source_signals(rows, mode, root, 2)
        old = len(initial)
        local = next((i+1 for i, poly in enumerate(initial) if signal_support(poly).bit_count() == 2), 1)
        gates = [(0, -2, 6), (old, local, 9), (old+1, 3, f), (old+2, -4, 6),
                 (old+3, 5, 8), (old+1, -6, f), (old+5, 7, 14),
                 (old+6, -local, 6), (old+7, 2, f)]
        ordinary = [((parent, abs(side)-1), full_input_table(side, fn)) for parent, side, fn in gates]
        for pins in ({}, {1: 0, 4: 1}):
            signals = [restrict_poly(poly, pins, 2) for poly in initial]
            full = compiled_states(signals, gates, 2)
            groups = []
            for i in range(old, len(full)):
                parts, direct, mask, n_centers = suffix_groups(signals, centers, gates, i)
                assert direct == full[i]
                assert mask.bit_count() <= 3*n_centers
                groups.append((parts, mask))
                stats["intermediate grouped states"] += 1
            for x in range(1 << 7):
                bits = [value(poly, x, 2) for poly in signals]
                expected = evaluate_gates(bits, ordinary)
                for j, (parts, mask) in enumerate(groups, old):
                    answers = [value(bias, x, 2) for _, bias in parts]
                    assert evaluate_groups(parts, x & mask, answers) == expected[j]
                    stats["signed state and query evaluations"] += 1
                if mode != "raw" and f == 6:
                    _, _, blocks = print_native(rows, mode == "decorated")
                    for row, block in zip(rows, blocks):
                        target = value(restrict_poly(row_failure(raw_names(7), row, 2), pins, 2), x, 2)
                        native_word = sum(b << j for j, b in enumerate(bits))
                        assert sum(all((native_word >> (abs(l)-1) & 1) == int(l < 0)
                                       for l in clause) for clause in block) == target
                        stats["original native rows"] += len(block)
    return stats


def guarded_bias_bits():
    stats = Counter()
    # Four dense parity updates followed by two signed selectors and further parity updates.
    n = 7
    base = raw_names(n)
    centers = list(range(n))
    gates = [(0, 2, 6), (7, 3, 6), (8, 4, 6), (9, 5, 6), (10, 6, 8),
             (11, 7, 8), (12, -2, 6), (13, 4, 6)]
    full = compiled_states(base, gates, 2)
    high = {}
    queries = {}
    for j in range(n, len(full)):
        parts, _, mask, active = suffix_groups(base, centers, gates, j)
        if active > 1:
            for site in range(n):
                if mask >> site & 1:
                    queries.setdefault(tuple(base[site].items()), len(queries))
            for _, bias in parts:
                queries.setdefault(tuple(sorted(bias.items())), len(queries))
            high[j] = (parts, mask)
    assert high and any(signal_support(dict(key)).bit_count() >= 5 for key in queries)
    assert len(queries) <= 6
    for answers in product((0, 1), repeat=len(queries)):
        projected = list(full)
        for j, (parts, mask) in high.items():
            x0 = sum(answers[queries[tuple(base[site].items())]] << site
                     for site in range(n) if mask >> site & 1)
            biases = [answers[queries[tuple(sorted(bias.items()))]] for _, bias in parts]
            bit = evaluate_groups(parts, x0, biases)
            projected[j] = {0: 1} if bit else {}
        for x in range(1 << n):
            outside = any(answers[index] != value(dict(key), x, 2) for key, index in queries.items())
            for j, (parent, side, table) in enumerate(gates, n):
                fn = full_input_table(side, table)
                for row in defining_rows((parent, abs(side)-1), fn, j):
                    if outside:
                        stats["query-guarded rows outside the cell"] += 1
                    else:
                        assert value(row_failure(projected, row, 2), x, 2) == 0
                        stats["query-guarded rows inside the cell"] += 1
            if not outside:
                assert all(value(projected[j], x, 2) == value(full[j], x, 2) for j in high)
    return stats


def all_prime_and_parity_controls():
    stats = Counter()
    side_sensitive_permutations = []
    for table in range(16):
        a, b = selector_and_bias(table, raw_names(1)[0])
        for state, side in product(range(2), repeat=2):
            assert gate_table_value(table, state, side) == (
                (value(a, side, 2)*state) ^ value(b, side, 2))
            stats["literal transition table entries"] += 1
        if a == {0: 1} and signal_support(b):
            side_sensitive_permutations.append(table)
    assert side_sensitive_permutations == [6, 9]
    for p, n, order in product((2, 3, 5, 7), (4, 7, 9), (0, 1)):
        ids = list(range(n))[::1 if order == 0 else -1]
        gates = []
        parent = ids[0]
        for side in ids[1:]:
            gates.append((parent, -(side+1) if side & 1 else side+1, 6))
            parent = n+len(gates)-1
        for pins in ({}, {ids[0]: 1, ids[1]: 0}):
            inputs = [restrict_poly(f, pins, p) for f in raw_names(n)]
            final = compiled_states(inputs, gates, p)[-1]
            free = n-len(pins)
            assert max(m.bit_count() for m in final) == (1 if p == 2 else free)
            stats["field-dependent surviving parity degrees"] += 1
        valid = [f for f in range(16) if f not in side_sensitive_permutations]
        gates = [(0, 2, valid[0])]
        for j, f in enumerate(valid[1:]):
            gates.append((n+j, (-1)**j*(j % n+1), f))
        full = compiled_states(raw_names(n), gates, p)
        for j in range(n, len(full)):
            current, support, centers = j, 0, set()
            while current >= n:
                father, lit, f = gates[current-n]
                a, b = selector_and_bias(f, signed_value(raw_names(n), lit, 2))
                if not a:
                    support |= signal_support(b)
                    break
                if a != {0: 1}:
                    support |= 1 << (abs(lit)-1)
                    centers.add(abs(lit)-1)
                else:
                    assert not signal_support(b)
                current = father
            else:
                support |= 1 << current
            assert signal_support(full[j]) & ~support == 0
            assert support.bit_count() <= len(centers)+1
            stats["all-prime nonparity state support bounds"] += 1
    return stats


def skew_budgets():
    q, d = 1 << 20000, 1 << 403
    upper = int(Fraction(12*q*(d+2+(1 << 390)), 1 << 16384))
    names = ((1 << 18)+1)*q+upper
    results = []
    for p, r in product((2, 3, 5), (1, 2)):
        cap = 3*d+(2 if p == 2 else 3)
        degree = (q >> 180)//cap
        assert cap*(upper+3) <= q >> 180
        assert degree >= max(32*(p-1)**2*r, 8*(p-1)*(upper+3))
        margin = log_lower(names, degree, p, r)-upper-(upper+2).bit_length()
        results.append((p, r, binary_floor(margin)))
    return upper.bit_length()-1, results


if __name__ == "__main__":
    print("All gate tables with shared state parents", arbitrary_state_tables())
    print("Additional low-degree queries for dense parity biases", guarded_bias_bits())
    print("Four prime fields and the two nonresetting tables", all_prime_and_parity_controls())
    print("Exact case and remaining proof exponent budgets", skew_budgets())
