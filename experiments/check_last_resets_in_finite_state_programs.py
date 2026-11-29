"""Literal one-hot programs, disjoint last-reset cells, guarded questions and size budgets."""

from collections import Counter
from itertools import product

from check_composed_gate_degree_in_native_resolution_proofs import log_lower
from check_partial_projection_of_multiscale_gate_names import binary_floor
from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    add, compose, defining_rows, evaluate_gates, multiply, raw_names, row_failure, value,
)
from finite_state_action_degrees import action_filtration, actual_states, compile_state_bits, compose_maps
from hard_restrictions_on_native_conjunction_chains import restrict_poly, signal_support, source_signals
from permutation_state_programs_with_resets import binary_state_questions, decode_state, last_reset_cells


def degree(poly):
    return max((m.bit_count() for m in poly), default=0)


def mixed_program(width, local, prime):
    identity = tuple(range(width))
    rotate = tuple((i+1) % width for i in identity)
    flip = tuple(-i % width for i in identity)
    quarter = compose_maps(rotate, rotate)
    constant = [(j,)*width for j in identity]
    pairs = [(flip, compose_maps(flip, rotate)), (rotate, constant[1]), (identity, quarter),
             (constant[1], flip), (quarter, compose_maps(quarter, rotate)),
             (constant[0], constant[-1]), (rotate, flip if prime == 2 else quarter),
             (rotate, constant[-1]), (flip, compose_maps(flip, rotate)),
             (constant[1], identity), (constant[1], constant[0]), (identity, rotate)]
    literals = (1, -local, 3, -4, 5, -2, 3, local, -1, 6, -local, 1)
    parents = (None, 0, 1, 2, 3, 4, 5, 2, 7, 8, 9, 10)
    return [(father, lit, *pair) for father, lit, pair in zip(parents, literals, pairs)]


def last_reset_programs():
    stats = Counter()
    rows = [(1, -2, 3), (3, -4, 5), (5, 6, -1)]
    for (prime, width, nu), mode, anchor in product(
            ((2, 4, 4), (3, 3, 3), (5, 5, 5)), ("raw", "bare", "decorated"), (0, 1)):
        old, centers = source_signals(rows, mode, anchor, prime)
        local = next((i+1 for i, f in enumerate(old) if signal_support(f).bit_count() == 2), 2)
        instructions = mixed_program(width, local, prime)
        gates, named = compile_state_bits(len(old), width, instructions, 1)
        for pins in ({}, {0: 1}, {2: 1, 4: 0}):
            signals = [restrict_poly(f, pins, prime) for f in old]
            images, overflow = compose(signals, gates, prime)
            assert overflow is None
            for child, (parents, table) in enumerate(gates, len(old)):
                for row in defining_rows(parents, table, child):
                    assert not row_failure(images, row, prime)
                    stats["literal multiplexer and constant clauses"] += 1
            data = []
            for i, ids in enumerate(named):
                cells, j, mask = last_reset_cells(signals, centers, instructions, i, prime, 1)
                assert len(cells) <= 8*j+1 and mask.bit_count() <= 3*j
                expanded = [{} for _ in ids]
                total_region = {}
                for region, hypothetical in cells:
                    assert not signal_support(region) & ~mask
                    assert not multiply(total_region, region, prime)
                    total_region = add(total_region, region, prime)
                    assert max(map(degree, hypothetical)) <= 2*nu
                    expanded = [add(current, multiply(region, state_bit, prime), prime)
                                for current, state_bit in zip(expanded, hypothetical)]
                    stats["nonempty disjoint last-reset cells"] += 1
                assert total_region == {0: 1}
                assert expanded == [images[k] for k in ids]
                assert max(map(degree, expanded)) <= 3*j+2*nu
                questions = [binary_state_questions(vector, prime) for _, vector in cells]
                assert all(degree(f) <= 2*nu for code in questions for f in code)
                data.append((cells, mask, questions))
            for x in range(64):
                old_bits = [value(f, x, prime) for f in signals]
                words = evaluate_gates(old_bits, gates)
                direct = actual_states(old_bits, instructions, 1)
                for i, (cells, mask, questions) in enumerate(data):
                    answers = [[value(f, x, prime) for f in code] for code in questions]
                    assert all(b in (0, 1) for code in answers for b in code)
                    assert decode_state(cells, x & mask, answers, prime, width) == direct[i]
                    assert [words[k] for k in named[i]] == [int(j == direct[i]) for j in range(width)]
                    stats["literal and decoded state vectors"] += 1
                if mode != "raw":
                    _, _, blocks = print_native(rows, mode == "decorated")
                    word = sum(bit << i for i, bit in enumerate(old_bits))
                    for row, block in zip(rows, blocks):
                        residual = restrict_poly(row_failure(raw_names(6), row, prime), pins, prime)
                        assert sum(all((word >> (abs(l)-1) & 1) == int(l < 0) for l in clause)
                                   for clause in block) == value(residual, x, prime)
                        stats["actual original native rows"] += len(block)
    return stats


def guarded_questions():
    stats = Counter()
    prime, width, n = 3, 3, 4
    old = raw_names(n)
    identity, cycle, reset = (0, 1, 2), (1, 2, 0), (2, 2, 2)
    instructions = [(None, 1, identity, cycle), (0, 2, identity, cycle), (1, -3, cycle, reset),
                    (2, 4, identity, cycle), (2, -1, reset, (1, 1, 1))]
    gates, named = compile_state_bits(n, width, instructions)
    rows = [(child, row) for child, (parents, table) in enumerate(gates, n)
            for row in defining_rows(parents, table, child)]
    query_indices = {}
    high = {}

    def question(poly):
        if not signal_support(poly):
            return None, int(bool(poly))
        key = tuple(sorted(poly.items()))
        return query_indices.setdefault(key, len(query_indices)), None

    def answer(reference, bits):
        index, fixed = reference
        return fixed if index is None else bits[index]

    for i in range(len(named)):
        cells, j, mask = last_reset_cells(old, list(range(n)), instructions, i, prime)
        if j:
            sites = [(v, question(old[v])) for v in range(n) if mask >> v & 1]
            codes = [[question(f) for f in binary_state_questions(vector, prime)] for _, vector in cells]
            high[i] = cells, sites, codes
    assert set(high) == {2, 3} and len(query_indices) <= 10
    for bits in product(range(2), repeat=len(query_indices)):
        constants = {}
        for i, (cells, sites, codes) in high.items():
            x0 = sum(answer(ref, bits) << v for v, ref in sites)
            code = [[answer(ref, bits) for ref in group] for group in codes]
            state = decode_state(cells, x0, code, prime, width)
            constants.update((k, int(j == state)) for j, k in enumerate(named[i]))
            if any(sum(b << v for v, b in enumerate(group)) >= width for group in code):
                stats["answer tuples with an unused binary code"] += 1
        for x in range(1 << n):
            guard = any(bits[index] != value(dict(key), x, prime) for key, index in query_indices.items())
            if guard:
                stats["guarded rows outside their cell"] += len(rows)
                continue
            actual = evaluate_gates([x >> j & 1 for j in range(n)], gates)
            projected = [constants.get(k, bit) for k, bit in enumerate(actual)]
            assert projected == actual
            for child, row in rows:
                assert any(projected[abs(l)-1] == int(l > 0) for l in row)
                stats["guarded rows on their true cell"] += 1
                if child in named[2]:
                    for v in named[1]:
                        if all((projected[abs(l)-1] ^ (abs(l)-1 == v)) == int(l < 0) for l in row):
                            stats["mixed premises false on independent retained bits"] += 1
    assert stats["mixed premises false on independent retained bits"] and stats["answer tuples with an unused binary code"]
    return stats


def width_budgets():
    stats = Counter()
    for prime, rank in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (5, 1)):
        width = prime**rank
        translations = [tuple(i+prime**j if i//prime**j % prime < prime-1 else i-(prime-1)*prime**j
                              for i in range(width)) for j in range(rank)]
        dims = action_filtration(width, translations, prime)
        exponents = [sum(word) for word in product(range(prime), repeat=rank)]
        assert dims == [sum(v >= j for v in exponents) for j in range(max(exponents)+2)]
        stats["elementary abelian action layers"] += len(dims)
    q, d = 1 << 20000, 1 << 403
    constant_cases, width_cases = [], []
    for p, r in product((2, 3, 5), (1, 2)):
        width = {2: 4, 3: 3, 5: 5}[p]
        beta = (width-1).bit_length()
        u = ((3+8*beta)*q*(d+2+(1 << 390))) >> 16384
        a = 3*d+2*width
        D = (q >> 180)//a
        assert a*(u+4) <= q >> 180 and D >= max(32*(p-1)**2*r, 8*(p-1)*(u+4))
        margin = log_lower(((1 << 18)+width)*q+u+2, D, p, r)-u-(u+2).bit_length()
        constant_cases.append((p, r, binary_floor(margin)))
        h = (p-1)*r
        # Uniform union bound at d=2^389 times a logarithmic factor.
        d0 = (1 << 389)*20002
        for b in (20000//(4*h+2), 20000//(2*h)):
            size = 1 << b
            for nu in (size, b+1):
                a0 = 3*d0+2*nu
                D0 = (q >> 180)//a0
                assert a0*4 <= q >> 180 and D0 >= max(32*(p-1)**2*r, 32*(p-1))
                exponent = log_lower(((1 << 18)+size)*q+2, D0, p, r)
                width_cases.append((p, r, b, nu == size, binary_floor(exponent)))
    return stats, constant_cases, width_cases


if __name__ == "__main__":
    print("Completed permutations and disjoint resets", last_reset_programs())
    print("Complete query leaves", guarded_questions())
    stats, constants, widths = width_budgets()
    print("Action dimensions and fixed-width exponent floors", stats, constants)
    print("Twenty-four growing-width budget floors", widths)
