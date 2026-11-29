"""Separated raw pivots assigned state-dependent bits on the actual native section."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_restricted_boundaries_and_native_prefix_tails import cycle_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_separated_coefficients_on_native_gap_sources import balls, boundary_checks, free_centers, incidence
from composed_degree_of_shared_boolean_gates import (
    defining_rows, evaluate_gates, gate_image, native_images, raw_names, row_failure, value,
)
from guarded_gate_projection_on_affine_cells import substitute
from hard_restrictions_on_native_conjunction_chains import signal_support
from suffix_selectors_of_binary_state_updates import full_input_table, gate_table_value


def reset_choice(table):
    for target in range(2):
        witness = []
        for state in range(2):
            options = [b for b in range(2) if gate_table_value(table, state, b) == target]
            if not options:
                break
            witness.append(options[0])
        if len(witness) == 2:
            return target, witness[0]+2*witness[1]
    return None


def local_steering():
    stats = Counter()
    for f in range(16):
        choice = reset_choice(f)
        active = any(gate_table_value(f, s, 0) != gate_table_value(f, s, 1) for s in range(2))
        if active:
            assert choice is not None
        elif choice is None:
            assert f in (5, 10)
        if choice:
            target, policy = choice
            for state in range(2):
                assert gate_table_value(f, state, policy >> state & 1) == target
                stats["local steering assignments"] += 1
    assert all(gate_table_value(6, 1-bit, bit) == 1 for bit in (0, 1))
    # The symmetric local lemma uses e<3. Each block choice pair costs only T^-2.
    for c in range(1, 1025):
        t = 8*(c+1)
        assert Fraction(3*(2*t*c+1), t*t) <= 1
        stats["transversal budgets"] += 1
    return stats


def first_transversal(groups, excluded):
    for selected in product(*groups):
        if all(b not in excluded[a] for a, b in combinations(selected, 2)):
            return selected
    return None


def functional_sections():
    stats = Counter()
    rng = Random(191)
    for length in (13, 19):
        rows = cycle_rows(length)
        q, graph = incidence(rows)
        excluded = balls(graph, 11)
        # Enumerate an explicit transversal for short finite blocks below the asymptotic LLL threshold.
        raw_side_order = list(range(length, 2*length))
        rng.shuffle(raw_side_order)
        groups = [raw_side_order[i:i+4] for i in range(0, len(raw_side_order)-3, 4)]
        while groups and first_transversal(groups, excluded) is None:
            groups.pop()
        pivots = first_transversal(groups, excluded)
        assert pivots and len(pivots) >= 2
        reads = [j for group in groups for j in group]
        pins, _, residual = free_centers(rows, pivots)
        stats["residual subfamily boundaries"] += boundary_checks(rows, residual, rng, False)
        for p, mode, root in product((2, 3, 5, 7), ("bare", "decorated"), (0, 1)):
            original = native_images(rows, mode == "decorated", root, p)
            pivot_mask = sum(1 << t for t in pivots)
            extra = next(i for i, f in enumerate(original)
                         if signal_support(f).bit_count() == 2 and not signal_support(f) & pivot_mask)
            _, old_count, blocks = print_native(rows, mode == "decorated")
            for style in ("parity", "mixed"):
                raw = raw_names(q)
                for i, b in pins.items():
                    raw[i] = {0: 1} if b else {}
                incoming = substitute(original[extra], raw, p)
                parent = extra
                gates, states = [], []
                found_resets = []
                for j, site in enumerate(reads):
                    active = [f for f in range(16) if any(
                        gate_table_value(f, s, 0) != gate_table_value(f, s, 1) for s in range(2))]
                    f = 6 if style == "parity" else active[(j*5+root) % len(active)]
                    sign = -1 if j & 1 else 1
                    fn = full_input_table(sign*(site+1), f)
                    assert not signal_support(incoming) & pivot_mask
                    if site in pivots:
                        target, policy = reset_choice(fn)
                        raw[site] = gate_image([incoming], policy, p)
                        found_resets.append(target)
                    incoming = gate_image([incoming, raw[site]], fn, p)
                    if site in pivots:
                        assert incoming == ({0: 1} if found_resets[-1] else {})
                    assert not signal_support(incoming) & pivot_mask
                    gates.append(((parent, site), fn))
                    states.append(incoming)
                    parent = old_count+len(gates)-1
                assert len(found_resets) == len(pivots)
                images = [substitute(f, raw, p) for f in original]
                full = images+states
                assert all(m.bit_count() <= 20 for poly in full for m in poly)
                for i, block in enumerate(blocks):
                    expected = row_failure(raw_names(q), residual[i], p) if i in residual else {}
                    failures = [row_failure(images, row, p) for row in block]
                    assert all(f == expected or not f for f in failures)
                    assert sum(bool(f) for f in failures) == bool(expected)
                    stats["native clauses under functional substitution"] += len(block)
                for i, (parents, fn) in enumerate(gates, old_count):
                    for row in defining_rows(parents, fn, i):
                        assert not row_failure(full, row, p)
                        stats["functional gate-clause polynomials"] += 1
                for _ in range(12):
                    x = rng.getrandbits(q)
                    vals = [value(poly, x, p) for poly in full]
                    assert evaluate_gates(vals[:old_count], gates) == vals
                    stats["complete native and state words"] += 1
                stats["raw pivots that are nonconstant functions"] += sum(
                    bool(signal_support(raw[t])) for t in pivots)
    assert stats["raw pivots that are nonconstant functions"]
    return stats


def bounded_intervals_with_reused_pivots():
    stats = Counter()
    rows = cycle_rows(25)
    q, graph = incidence(rows)
    pivots = [25+i for i in (0, 9, 18)]
    excluded = balls(graph, 11)
    assert all(j not in excluded[i] for i, j in combinations(pivots, 2))
    pins, _, residual = free_centers(rows, pivots)
    for p, decorated, anchor in product((2, 3, 5, 7), (False, True), (0, 1)):
        raw = raw_names(q)
        for i, b in pins.items():
            raw[i] = {0: 1} if b else {}
        previous = None
        for i, pivot in enumerate(pivots):
            incoming = raw[25+2+i]
            if previous is not None:
                incoming = gate_image([incoming, raw[previous]], 6, p)
            raw[pivot] = incoming
            assert not gate_image([incoming, raw[pivot]], 6, p)
            assert signal_support(raw[pivot]).bit_count() == i+1
            assert max(m.bit_count() for m in raw[pivot]) == (1 if p == 2 else i+1)
            previous = pivot
            stats["causally reused pivot equations"] += 1
        images = [substitute(f, raw, p) for f in native_images(rows, decorated, anchor, p)]
        _, _, blocks = print_native(rows, decorated)
        for i, block in enumerate(blocks):
            expected = row_failure(raw_names(q), residual[i], p) if i in residual else {}
            failures = [row_failure(images, row, p) for row in block]
            assert all(f == expected or not f for f in failures)
            assert sum(bool(f) for f in failures) == bool(expected)
            stats["native rows after chained pivot substitution"] += len(block)
    for p, depth in product((2, 3, 5), range(1, 9)):
        layer = raw_names(1 << depth)
        for level in range(1, depth+1):
            parents = []
            for i in range(0, len(layer), 2):
                incoming = gate_image(layer[i:i+2], 8, p)
                pivot = incoming
                assert not gate_image([incoming, pivot], 6, p)
                assert max(m.bit_count() for m in pivot) == 1 << level
                parents.append(pivot)
                stats["binary-tree dependency equations"] += 1
            layer = parents
    return stats


if __name__ == "__main__":
    print("Steering and conflict-graph parameters", local_steering())
    print("Free raw pivots at both true native sections", functional_sections())
    print("Cross-stream reuse and the exponential degree at growing height",
          bounded_intervals_with_reused_pivots())
