"""Exact action-module degrees, normal discrepancy groups and literal multiplexers."""

from collections import Counter
from itertools import permutations, product

from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    compose, defining_rows, evaluate_gates, native_images, raw_names, row_failure,
    truth_coefficients, value,
)
from finite_state_action_degrees import (
    action_filtration, actual_states, compile_state_bits, compose_maps, difference,
    generated_monoid, inverse,
)


def is_prime_power_order(order, prime):
    while order % prime == 0:
        order //= prime
    return order == 1


def all_three_state_monoids():
    stats = Counter()
    transformations = list(product(range(3), repeat=3))
    for a, b in product(transformations, repeat=2):
        generated = generated_monoid(3, (a, b))
        for p in (2, 3, 5):
            dims = action_filtration(3, (a, b), p)
            bounded = all(len(set(g)) == 3 for g in generated) and is_prime_power_order(len(generated), p)
            assert (dims[-1] == 0) == bounded
            stats["finite monoid/field comparisons"] += 1
            stats["bounded cases"] += bounded
            # Independent differences of actual reachable one-hot vectors, without row reduction.
            vectors = {tuple(int(i == j) for i in range(3)) for j in range(3)}
            for d in range(1, 5):
                vectors = {tuple(y) for v in vectors for g in (a, b)
                           if any(y := difference(g, v, p))}
                assert bool(vectors) == (not bounded or d < len(dims)-1)
                stats["witness coefficient lengths"] += 1
    return stats


def coset_filtrations():
    stats = Counter()
    sq = ((1, 2, 3, 0), (0, 3, 2, 1))
    translations = tuple(tuple(i ^ bit for i in range(8)) for bit in (1, 2, 4))
    assert action_filtration(4, sq, 2) == [4, 3, 2, 1, 0]
    assert action_filtration(4, tuple(tuple(i ^ bit for i in range(4)) for bit in (1, 2)), 2) == [4, 3, 1, 0]
    assert action_filtration(8, translations, 2) == [8, 7, 4, 1, 0]
    moves = (tuple((i//3)*3+(i+1) % 3 for i in range(9)),
             tuple(((i//3+1) % 3)*3+i % 3 for i in range(9)))
    assert action_filtration(9, moves, 3) == [9, 8, 6, 3, 1, 0]
    for width in (2, 3, 4):
        perms = list(permutations(range(width)))
        base_gens = (tuple((j+1) % width for j in range(width)), (1, 0, *range(2, width)))
        group = generated_monoid(width, base_gens)
        for zero, one in product(perms, repeat=2):
            diff = compose_maps(inverse(zero), one)
            conjugates = {compose_maps(compose_maps(g, diff), inverse(g)) for g in group}
            normal = generated_monoid(width, conjugates)
            for p in (2, 3, 5):
                dims = action_filtration(width, (diff,), p, fixed=base_gens)
                assert dims == action_filtration(width, normal, p)
                assert (dims[-1] == 0) == is_prime_power_order(len(normal), p)
                stats["normal discrepancy comparisons"] += 1
    return stats


def finite_difference_controls():
    stats = Counter()
    for p, g in ((2, (1, 2, 0)), (3, (1, 0, 2)), (5, (1, 2, 0)), (2, (1, 1, 2)),
                 (3, (1, 1, 2)), (5, (1, 1, 2))):
        v = [1, 0, 0]
        for n in range(1, 11):
            v = difference(g, v, p)
            counted = [0]*3
            for x in range(1 << n):
                state = 0
                for _ in range(x.bit_count()):
                    state = g[state]
                counted[state] = (counted[state]+(-1)**(n-x.bit_count())) % p
            assert counted == v and any(v)
            stats["wrong-order and idempotent corners"] += 1 << n
    for n in range(1, 9):
        a, b = (1, 0, 2), (0, 2, 1)
        for labels in product((a, b), repeat=n):
            runs = 1+sum(g != h for g, h in zip(labels, labels[1:]))
            tables = [0, 0, 0]
            for x in range(1 << n):
                state = 1
                for j, g in enumerate(labels):
                    if x >> j & 1:
                        state = g[state]
                tables[state] |= 1 << x
            degree = max(mask.bit_count() for table in tables for mask, c in
                         enumerate(truth_coefficients(n, table, 2)) if c)
            assert degree == runs
            stats["exact alternating-transposition schedules"] += 1
    generator = (1, 2, 3, 4, 5, 0)
    vectors = [[int(i == j) for i in range(6)] for j in range(6)]
    for d in range(1, 25):
        vectors = [difference(generator, v, 2) for v in vectors]
        assert any(sum(v[1::2]) % 2 for v in vectors) == (d == 1)
        assert any((v[0]+v[3]) % 2 for v in vectors)
        stats["observable-specific cyclic layers"] += 1
    return stats


def native_multiplexers():
    stats = Counter()
    rows = [(1, -2, 3), (3, 4, -5), (5, -6, 1)]
    for p, width, cap in ((2, 4, 3), (3, 3, 2)):
        rotation = tuple((i+1) % width for i in range(width))
        flip = tuple(-i % width for i in range(width))
        group = generated_monoid(width, (rotation, flip))
        for mode, anchor in product(("raw", "bare", "decorated"), (0, 1)):
            initial = raw_names(6) if mode == "raw" else native_images(rows, mode == "decorated", anchor, p)
            two_site = next((i+1 for i, f in enumerate(initial)
                             if any(m.bit_count() == 2 for m in f)), 2)
            instructions = []
            for j in range(14):
                father = None if not j else (j-1 if j != 8 else 2)
                control = (1, -2, two_site, -4, 5, -6)[j % 6]
                zero = flip if j % 3 == 0 else sorted(group)[j % len(group)]
                relative = rotation if p == 3 or j % 2 else flip
                one = compose_maps(zero, relative)
                instructions.append((father, control, zero, one))
            assert any(compose_maps(z, t) != compose_maps(t, z) for _, _, z, _ in instructions
                       for _, _, t, _ in instructions)
            gates, states = compile_state_bits(len(initial), width, instructions)
            images, excess = compose(initial, gates, p, 2*cap)
            assert excess is None
            for child, (parents, table) in enumerate(gates, len(initial)):
                for row in defining_rows(parents, table, child):
                    assert not row_failure(images, row, p)
                    stats["literal multiplexer and constant clauses"] += 1
            for x in range(64):
                old = [value(f, x, p) for f in initial]
                values = evaluate_gates(old, gates)
                direct = actual_states(old, instructions)
                for i, ids in enumerate(states):
                    assert [values[k] for k in ids] == [int(j == direct[i]) for j in range(width)]
                    assert all(values[k] == value(images[k], x, p) for k in ids)
                    stats["complete permutation state vectors"] += 1
                if mode != "raw":
                    _, _, blocks = print_native(rows, mode == "decorated")
                    word = sum(bit << j for j, bit in enumerate(old))
                    for row, block in zip(rows, blocks):
                        assert sum(all((word >> (abs(l)-1) & 1) == int(l < 0) for l in clause)
                                   for clause in block) == value(row_failure(raw_names(6), row, p), x, p)
                        stats["original native row evaluations"] += len(block)
    return stats


if __name__ == "__main__":
    print("All pairs of three-state maps", all_three_state_monoids())
    print("Exact layers and normalized permutation pairs", coset_filtrations())
    print("Independent top coefficients and switches", finite_difference_controls())
    print("Actual signed selectors and bounded-arity state bits", native_multiplexers())
