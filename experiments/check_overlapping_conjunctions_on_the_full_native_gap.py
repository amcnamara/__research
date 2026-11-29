"""Common case variables, repeated-prefix compression and actual mixed gate premises."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_composed_gate_degree_in_native_resolution_proofs import log_lower
from check_partial_projection_of_multiscale_gate_names import binary_floor
from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    add, defining_rows, evaluate_gates, multiply, raw_names, row_failure, value,
)
from hard_restrictions_on_native_conjunction_chains import (
    classify_prefixes, local_options, prefix_program, restrict_poly, signal_support,
    source_residual, source_signals,
)


def mixed_interpolation():
    stats = Counter()
    source = [(1, -2, 3), (3, 4, -5), (5, -6, 7)]
    q = 7
    for prime, mode, anchor in product((2, 3), ("raw", "bare", "decorated"), (0, 1)):
        base, centers = source_signals(source, mode, anchor, prime)
        two_site = next((j+1 for j, f in enumerate(base) if signal_support(f).bit_count() == 2), 1)
        sequences = [(1, 2), (1, 2, 3, 4, -5, 6, 7),
                     (1, 2, 3, 4, -5, 6, 7, -1), (-6, two_site, 3, -2, 4),
                     (1, 2, *([1, 2]*40)), (two_site, 1, two_site, -two_site, 7)]
        gates, paths = prefix_program(sequences, len(base))
        assert len(gates) < sum(len(seq)-1 for seq in sequences)
        for pins in ({}, {6: 0}, local_options(source, q, q+1)[2]):
            section = [restrict_poly(f, pins, prime) for f in base]
            residual = source_residual(source, pins)
            if mode != "raw":
                _, _, blocks = print_native(source, mode == "decorated")
                for i, block in enumerate(blocks):
                    failures = [row_failure(section, row, prime) for row in block]
                    expected = row_failure(raw_names(q), residual[i], prime) if i in residual else {}
                    assert all(not f or f == expected for f in failures)
                    assert sum(bool(f) for f in failures) == bool(expected)
                    stats["pinned native clause images"] += len(block)
            truths, low, high_mask, costs = classify_prefixes(sequences, paths, section, centers, 2, prime)
            assert high_mask.bit_count() <= 3*sum(j for j in costs if j > 2)
            low_polys = {}
            low_index = {}
            for name in sorted(low):
                key = tuple(sorted(truths[name].items()))
                if key not in low_polys:
                    low_polys[key] = len(base)+len(low_polys)
                low_index[name] = low_polys[key]
            assert len(low_polys) <= (8*2+2)*len(sequences)
            for x in range(1 << q):
                old_bits = [value(f, x, prime) for f in section]
                full = evaluate_gates(old_bits, gates)
                assert all(full[j] == value(f, x, prime) for j, f in truths.items())
                stats["complete restricted circuit words"] += 1
            sites = [i for i in range(q) if high_mask >> i & 1]
            abstract_names = raw_names(len(base)+len(low_polys))
            for settings in product((0, 1), repeat=len(sites)):
                leaf = dict(zip(sites, settings))
                x0 = sum(v << i for i, v in leaf.items())
                cell = {0: 1}
                for site, chosen in leaf.items():
                    axis = {1 << site: 1}
                    cell = multiply(cell, axis if chosen else add({0: 1}, axis, prime, -1), prime)
                raw_pullback = list(section)
                independent = abstract_names[:len(base)]
                for name, f in sorted(truths.items()):
                    if name in low:
                        raw_pullback.append(f)
                        independent.append(abstract_names[low_index[name]])
                    else:
                        constant = {0: 1} if value(f, x0, prime) else {}
                        raw_pullback.append(constant)
                        independent.append(constant)
                for child, (parents, table) in enumerate(gates, len(base)):
                    for row in defining_rows(parents, table, child):
                        projected = row_failure(raw_pullback, row, prime)
                        assert not multiply(cell, projected, prime)
                        if child not in low and any(j in low for j in parents):
                            raw_guard = multiply(cell, row_failure(independent, row, prime), prime)
                            stats["nonzero guarded mixed premises on independent names"] += bool(raw_guard)
                        stats["guarded defining-row pullbacks"] += 1
                stats["exceptional-support assignments"] += 1
            stats["kept prefix occurrences"] += len(low)
            stats["distinct kept functions"] += len(low_polys)
    assert stats["nonzero guarded mixed premises on independent names"] > 0
    assert stats["kept prefix occurrences"] > 5*stats["distinct kept functions"]
    return stats


def concrete_budget():
    # All powers refer to counts or probabilities in the growing proof, not enumerated circuits.
    q = 1 << 20000
    cutoff = 1 << 403
    decay = Fraction(1, 1 << 389)
    assert cutoff*decay == 16384
    upper_tail = Fraction(3*q*(cutoff+1+(1 << 390)), 1 << 16384)
    case_sites = int(upper_tail)
    base_count = ((1 << 18)+8*cutoff+2)*q
    degree_budget = q >> 180
    old_degree = degree_budget//(3*cutoff)
    checks = []
    for p, r in product((2, 3, 5), (1, 2)):
        assert 3*cutoff*(case_sites+3) <= degree_budget
        assert old_degree >= max(32*(p-1)**2*r, 8*(p-1)*(case_sites+3))
        estimate = log_lower(base_count, old_degree, p, r)
        gap = estimate-case_sites-(case_sites+2).bit_length()
        assert 2*gap >= estimate
        checks.append((p, r, binary_floor(gap)))
    return case_sites.bit_length()-1, checks


if __name__ == "__main__":
    print("Shared prefixes and genuine mixed axioms", mixed_interpolation())
    print("Exact tail and fixed-prime budget floors", concrete_budget())
