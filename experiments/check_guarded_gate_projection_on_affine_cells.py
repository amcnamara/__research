"""Syntactic guarded projections, cell certificates, high-degree native gate names."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    add, defining_rows, evaluate_gates, gate_image, multiply, native_images,
    raw_names, row_failure, value,
)
from guarded_gate_projection_on_affine_cells import (
    axis_polynomials, leaf_certificate, prefix_and_pair_gates, prefix_leaves,
)


def factors_for_row(names, row, p):
    return [row_failure(names, (literal,), p) for literal in row]


def replay_bridge(factors, frame, fixed, p, stats):
    masks = axis_polynomials(frame, p)[:fixed]
    weights, failure = leaf_certificate(factors, frame, fixed, p)
    for x in range(1 << len(frame)):
        running = 0
        outside = False
        for mismatch, coefficient in zip(masks, weights):
            e = value(mismatch, x, p)
            running = (running+e*value(coefficient, x, p)) % p
            outside |= bool(e)
            assert outside or running == 0
            stats["guarded multiplication and addition assignments"] += 1
        row_true = any(value(f, x, p) == 0 for f in factors)
        assert (running != 0 or row_true) and running == value(failure, x, p)
        remaining = list(range(1, p))
        bridge = row_true or running in remaining
        guarded_sum = outside or running == 0
        for v in range(1, p):
            previous = bridge
            remaining.remove(v)
            assert (running-(running-v)) % p == v
            bridge = outside or row_true or running in remaining
            assert previous and guarded_sum and bridge
            stats["nonzero field-value eliminations"] += 1
        assert bridge == (outside or row_true)
    stats["certified clause products"] += 1
    stats["nonzero unguarded clause products"] += bool(failure)


def literal_cell_certificates():
    rng = Random(23974)
    stats = Counter()
    n = 5
    for p, table, fixed in product((2, 3, 5), range(16), (1, 3, 5)):
        masks = [1 << j for j in range(n)]
        rng.shuffle(masks)
        if p == 2:
            for _ in range(8):
                i, j = rng.sample(range(n), 2)
                masks[i] ^= masks[j]
        frame = [(m, rng.randrange(2)) for m in masks]
        axes = axis_polynomials(frame, p)
        raw = raw_names(n)
        image = gate_image(raw[:2], table, p)
        for j in range(fixed):
            noisy = add({0: 1}, raw[(j+2) % n], p, rng.randrange(1, p))
            image = add(image, multiply(axes[j], noisy, p), p)
        names = [*raw, image]
        for row in defining_rows((0, 1), table, n):
            replay_bridge(factors_for_row(names, row, p), frame, fixed, p, stats)
        replay_bridge([image, add(image, {0: 1}, p, -1)], frame, fixed, p, stats)
    # The all-zero branch of a coordinate decision list needs every one of its pins
    # for the row copying the parity to a representative fixed to zero.
    for h in (4, 8, 12):
        frame = [(1 << j, 0) for j in range(h)]
        names = raw_names(h)
        previous = 0
        for j in range(1, h):
            next_name = len(names)
            names.append(gate_image([names[previous], names[j]], 6, 2))
            assert all(not row_failure(names, row, 2)
                       for row in defining_rows((previous, j), 6, next_name))
            previous = next_name
        parity = names[previous]
        copy_site = len(names)
        names.append({})
        failures = [row_failure(names, row, 2) for row in defining_rows((previous,), 2, copy_site)]
        assert failures == [{}, parity]
        weights, full_failure = leaf_certificate([parity, {0: 1}], frame, h, 2)
        assert full_failure == parity and weights == [{0: 1}]*h
        for pins in range((1 << h)-1):
            missing = ((1 << h)-1) ^ pins
            witness = missing & -missing
            assert witness & pins == 0 and value(parity, witness, 2) == 1
            stats["insufficient proper subguards"] += 1
    try:
        leaf_certificate([{3: 1}], [(1, 1), (2, 0)], 1, 2)
    except ValueError as e:
        assert "fail in the leaf" in str(e)
    else:
        raise AssertionError("an incorrect AND representative passed the cell check")
    return stats


def native_prefix_controls():
    stats = Counter()
    for n, p, decorated, anchor in product((4, 6), (2, 3), (False, True), (0, 1)):
        source = [(i+1, -((i+1) % n+1), (i+2) % n+1) for i in range(n)]
        _, old_count, blocks = print_native(source, decorated)
        old = native_images(source, decorated, anchor, p)
        assert len(old) == old_count
        raw = raw_names(n)
        for row, block in zip(source, blocks):
            expected = row_failure(raw, row, p)
            actual = [row_failure(old, native_row, p) for native_row in block]
            assert actual.count(expected) == 1 and all(f == expected or not f for f in actual)
            stats["actual native clause images"] += len(block)
        gates = prefix_and_pair_gates(list(range(n)), old_count)
        coverage = [0]*(1 << n)
        pairs = [multiply(raw[i], raw[i+1], p) for i in range(0, n, 2)]
        for path, prefix in prefix_leaves(n):
            names = old+prefix+pairs
            decisions = dict(path)
            for gate_index, (parents, fn) in enumerate(gates):
                for row in defining_rows(parents, fn, old_count+gate_index):
                    f = row_failure(names, row, p)
                    if f:
                        assert gate_index < n-1 and gate_index in decisions
                        equality = raw[gate_index] if decisions[gate_index] else add(
                            {0: 1}, raw[gate_index], p, -1)
                        assert not multiply(f, equality, p)
                        stats["rows requiring one guard"] += 1
                    stats["guarded native extension rows"] += 1
            for x in range(1 << n):
                if all(x >> j & 1 == b for j, b in path):
                    coverage[x] += 1
                    physical = [value(f, x, p) for f in old]
                    assert evaluate_gates(physical, gates) == [value(f, x, p) for f in names]
                    stats["full extended native words"] += 1
        assert coverage == [1]*(1 << n)
        for j in reversed(range(n-1)):
            zero_child = add(raw[j], {0: 1}, p, -1)
            one_child = add({}, raw[j], p, -1)
            assert add(zero_child, one_child, p) == {0: p-1}
            for x in range(1 << n):
                parent = any(x >> i & 1 == 0 for i in range(j))
                left = parent or value(zero_child, x, p) == 0
                right = parent or value(one_child, x, p) == 0
                assert (left and right) == parent
                stats["sibling guard resolutions"] += 1
    return stats


def row_reduced_bases(n):
    for dimension in range(n+1):
        for pivots in combinations(range(n), dimension):
            choices = [(i, j) for i, pivot in enumerate(pivots)
                       for j in range(pivot+1, n) if j not in pivots]
            for mask in range(1 << len(choices)):
                rows = [1 << j for j in pivots]
                for bit, (i, j) in enumerate(choices):
                    rows[i] |= (mask >> bit & 1) << j
                yield pivots, rows


def disjoint_pair_flats():
    stats = Counter()
    for pairs in (1, 2, 3):
        n = 2*pairs
        outputs = [sum(int((word >> (2*j) & 3) == 3) << j for j in range(pairs))
                   for word in range(1 << n)]
        largest = 0
        for pivots, rows in row_reduced_bases(n):
            pivot_mask = sum(1 << j for j in pivots)
            offsets = [0]
            for row in rows:
                offsets += [x ^ row for x in offsets]
            rank_ok = all(len({x >> (2*j) & 3 for x in offsets}) <= 2 for j in range(pairs))
            for base in range(1 << n):
                if base & pivot_mask:
                    continue
                expected = [outputs[base]]
                for row in rows:
                    diff = outputs[base ^ row] ^ outputs[base]
                    expected += [v ^ diff for v in expected]
                affine = all(outputs[base ^ x] == v for x, v in zip(offsets, expected))
                assert affine == rank_ok
                if affine:
                    largest = max(largest, len(offsets))
                stats["complete affine cosets"] += 1
                stats["affine output vectors tested"] += len(offsets)
        assert largest == 1 << pairs
    return stats


if __name__ == "__main__":
    print("Literal and Boolean row certificates", literal_cell_certificates())
    print("Mixed prefix and independent pair names on both full prints", native_prefix_controls())
    print("Exact leaf capacity for disjoint products", disjoint_pair_flats())
