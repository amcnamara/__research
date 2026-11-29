"""Recognize the exact layer promise and test conditional state behavior on both real prints."""

from collections import Counter
from itertools import product

from check_sat_loss_at_five_row_junctions import print_native
from check_state_dependent_addresses_on_the_native_gap import degree, program
from composed_degree_of_shared_boolean_gates import compose, multiply, native_images, raw_names, row_failure, value
from finite_state_action_degrees import action_filtration, compose_maps
from hard_restrictions_on_native_conjunction_chains import restrict_poly
from row_addressed_permutations_and_toggle_cancellation import (
    addressed_cells, apply_layer, factorized_value, max_pure_support, recognize_layer, region_support,
    row_implications, transition_kind,
)
from satisfying_forest_pins_for_sparse_native_parities import native_atoms, native_parity
from state_dependent_addresses_on_sparse_affine_continuations import compile_addressed_states, grouped_state


def layer_recognition():
    stats = Counter()
    for width, count in ((3, 2), (3, 3), (4, 1)):
        choices = [(0, j, j) for j in range(width)]
        choices.extend((a, j, k) for a in range(count) for j in range(width) for k in range(width) if j != k)
        for layer in product(choices, repeat=width):
            result = recognize_layer(layer)
            maps = [apply_layer(layer, x) for x in range(1 << count)]
            assert (result[0] == "invalid") == any(transition_kind(g) == "partial" for g in maps)
            if result[0] == "invalid":
                x = result[1]
                assert x.bit_count() <= 1 and transition_kind(maps[x]) == "partial"
                stats["partial-transition certificates of weight at most one"] += 1
            else:
                for x, g in enumerate(maps):
                    assert factorized_value(result, x) == g
                    stats["exact admitted transition maps"] += 1
            stats["complete layer classifications"] += 1
    return stats


def two_block_layers(block, a, b):
    width = 2*block
    exchange = tuple((j+block) % width for j in range(width))
    identity = tuple(range(width))
    h0 = tuple((j+1) % block if j < block else j for j in identity)
    h1 = tuple(j if j < block else block+(j+1) % block for j in identity)
    both = compose_maps(h0, h1)
    first = [(a if j < block else b, exchange[j], exchange[both[j]]) for j in identity]
    one = [(a, j, 1) for j in identity]
    last = [(b if j < block else a, j, both[j]) for j in identity]
    return [(None, first), (0, one), (1, last), (0, last)], (h0, h1), exchange


def native_row_implications():
    rows = [(1, -2, 3), (3, 4, -5)]
    stats = Counter()
    for prime, mode, anchor in product((2, 3), ("raw", "bare", "decorated"), (0, 1)):
        width = 2*prime
        old = raw_names(5) if mode == "raw" else native_images(rows, mode == "decorated", anchor, prime)
        local = next((i for i, f in enumerate(old) if degree(f) == 2), 1)
        steps, relative, exchange = two_block_layers(prime, 0, local)
        assert len(action_filtration(width, relative, prime, (exchange,)))-1 == prime
        clauses, ids = row_implications(len(old), width, steps, 1)
        assert all(len(row) <= 3 for row in clauses)
        for x in range(32):
            old_bits = [value(f, x, prime) for f in old]
            word = sum(bit << j for j, bit in enumerate(old_bits))
            full = [*old_bits, *[int(j == 1) for j in range(width)]]
            states = []
            for parent, layer in steps:
                start = 1 if parent is None else states[parent]
                g = factorized_value(recognize_layer(layer), word)
                assert g == apply_layer(layer, word)
                state = g[start]
                states.append(state)
                full.extend(int(j == state) for j in range(width))
            assert all(any(full[abs(l)-1] == int(l > 0) for l in row) for row in clauses)
            stats["complete printed row implications"] += len(clauses)
            for i, names in enumerate(ids):
                for j, v in enumerate(names):
                    full[v] ^= 1
                    assert any(all(full[abs(l)-1] == int(l < 0) for l in row)
                               for row in clauses if abs(row[-1]) == v+1)
                    full[v] ^= 1
                    stats["detected incorrect one-hot coordinates"] += 1
            if mode != "raw":
                _, _, blocks = print_native(rows, mode == "decorated")
                for row, block0 in zip(rows, blocks):
                    assert sum(all(full[abs(l)-1] == int(l < 0) for l in clause) for clause in block0
                               ) == value(row_failure(raw_names(5), row, prime), x, prime)
                    stats["original printed native rows"] += len(block0)
    return stats


def odd_prime_cells():
    stats = Counter()
    rows = [(1, -2, 3), (-3, 4, 5), (-5, -6, 1)]
    for p, mode, anchor in product((3, 5, 7), ("raw", "bare", "decorated"), (0, 1)):
        _, atoms, names = native_atoms(rows, mode, anchor)
        old = raw_names(6) if mode == "raw" else native_images(rows, mode == "decorated", anchor, p)
        instructions = program(6, len(old), names, False)
        gates, state_ids, _ = compile_addressed_states(len(old), instructions, 1)
        for pins in ({}, {1: 0, 5: 1}):
            signals = [restrict_poly(f, pins, p) for f in old]
            images, excess = compose(signals, gates, p)
            assert excess is None
            for i, sid in enumerate(state_ids):
                regions = addressed_cells(instructions, i, names, atoms, pins, 1)
                _, j, _, _ = grouped_state(instructions, i, names, atoms, pins, 1)
                b = max_pure_support(instructions, i, names)
                assert len(regions) <= j+1 and degree(images[sid]) <= 4*j+2*b+2
                union = 0
                for region, mask, _, pure in regions:
                    sites = region_support(region, mask, atoms, pins)
                    assert sites.bit_count() <= 4*j+2*b+2 and pure.bit_count() <= b
                    union |= sites
                assert union.bit_count() <= 4*j+2+2*b*(j+1)
                for x in range(64):
                    allowed = [(mask, offset) for region, mask, offset, _ in regions if value(region, x, 2)]
                    assert len(allowed) == 1
                    poly = restrict_poly(native_parity(*allowed[0], atoms), pins, 2)
                    assert value(poly, x, 2) == value(images[sid], x, p)
                    stats["odd-prime decoded cell words"] += 1
                stats["cell support and degree budgets"] += 1
    for n in (4, 7, 10):
        base = raw_names(n)
        names = [(1 << i, 0) for i in range(n)]
        for repeated in (False, True):
            order = [i for i in range(n) for _ in range(2 if repeated else 1)]
            instructions = [(j-1 if j else None, (1 << i, 0), (1 << i, 1)) for j, i in enumerate(order)]
            gates, ids, _ = compile_addressed_states(n, instructions)
            maxb = max(max_pure_support(instructions, i, names) for i in range(len(ids)))
            assert maxb == (2 if repeated else n)
            for p in (3, 5, 7):
                images, _ = compose(base, gates, p)
                assert max(degree(images[i]) for i in ids) == (1 if repeated else n)
                stats["uncancelled and paired toggle degree comparisons"] += 1
    return stats


def verifier_with_a_third_state():
    rows = [(1, -2, 3), (-1, 3, -4), (2, -3, 4)]
    steps = []
    for row in rows:
        for k, lit in enumerate(row):
            j = abs(lit)-1
            accept, reject = (1, 0) if k < 2 else (0, 2)
            when_zero, when_one = (reject, accept) if lit > 0 else (accept, reject)
            good = 1 if k < 2 else 0
            steps.append([(j, when_zero, when_one), (j, good, good), (j, 2, 2)])
    assert any(recognize_layer(layer)[0] == "invalid" for layer in steps)
    for x in range(16):
        state = 0
        for layer in steps:
            state = apply_layer(layer, x)[state]
        passes = all(any((x >> (abs(l)-1) & 1) == int(l > 0) for l in row) for row in rows)
        assert (state == 0) == passes
    return len(steps), 16


def conjunction_prefixes():
    stats = Counter()
    rows = [(1, -2, 3), (3, 4, -5)]
    for mode, anchor in product(("raw", "bare", "decorated"), range(2)):
        base, _, names = native_atoms(rows, mode, anchor)
        local = next((i for i, (m, _) in enumerate(names) if m >> 5), 1)
        tests = [((1 << a) ^ (1 << b), c) for a, b, c in
                 [(0, local, 1), (2, 3, 0), (3, 4, 0), (2, 4, 1)]*15]
        # With a zero branch value the state multiplies by the other branch's test.
        steps = [(i-1 if i else None, (0, 0), test) for i, test in enumerate(tests)]
        gates, ids, forms = compile_addressed_states(len(base), steps, 1)
        for p in (2, 3, 5):
            old = raw_names(5) if mode == "raw" else native_images(rows, mode == "decorated", anchor, p)
            images, _ = compose(old, gates, p)
            previous = {0: 1}
            for i, test in enumerate(tests):
                previous = multiply(previous, images[forms[test]], p)
                assert previous == images[ids[i]]
                stats["literal conjunction prefixes over three fields"] += 1
            distinct = {tuple(sorted(images[s].items())) for s in ids}
            assert len(distinct) <= 4
            stats["distinct retained prefix functions"] += len(distinct)
    return stats


if __name__ == "__main__":
    print("Three-state and four-state exhaustive recognitions", layer_recognition())
    print("Different addresses inside two permuted blocks", native_row_implications())
    print("Odd-prime last resets with cancelling toggles", odd_prime_cells())
    print("Sparse parity conjunctions with all prefixes named", conjunction_prefixes())
    print("Rank-two clauses in a full verifier", verifier_with_a_third_state())
