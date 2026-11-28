"""Check shortest trace witnesses against cyclic state sums and literal clause packets."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from counted_boundaries_on_a_private_clause_cycle import (
    CountedClauseCycle, CyclePacket, LocalTransfer, classify_trace_order, matrix_product,
    polynomial_counts, trace_order_witness,
)


def cyclic_trace(matrices, word):
    """Enumerate all two-state paths that close, without multiplying matrices."""
    if not word:
        return 2
    return sum(
        prod(matrices[letter][2 * state[j] + state[(j + 1) % len(word)]]
             for j, letter in enumerate(word))
        for state in product((0, 1), repeat=len(word))
    )


def shortest_trace_gaps(matrices):
    letters = range(len(matrices))
    for depth in range(3):
        gaps = set()
        for context in product(letters, repeat=depth):
            for i in letters:
                for j in range(i):
                    gap = cyclic_trace(matrices, context + (i, j)) - cyclic_trace(matrices, context + (j, i))
                    if gap:
                        gaps.add(abs(gap))
        if gaps:
            return depth, gaps
    return None, set()


def check_alphabet(matrices):
    depth, gaps = shortest_trace_gaps(matrices)
    witness = trace_order_witness(matrices)
    commuting = all(matrix_product(a, b) == matrix_product(b, a) for a in matrices for b in matrices)
    assert classify_trace_order(iter(matrices)) == (commuting, witness)
    if depth is None:
        assert witness is None
        return None
    context, i, j = witness
    assert len(context) == depth and 0 <= i < len(matrices) and 0 <= j < len(matrices)
    assert all(0 <= letter < len(matrices) for letter in context)
    gap = cyclic_trace(matrices, context + (i, j)) - cyclic_trace(matrices, context + (j, i))
    assert abs(gap) in gaps
    return depth


def conjugate_upper(a, b, d, shear):
    # Conjugate [[a,b],[0,d]] by [[1,0],[shear,1]].
    return (a - shear * b, b, shear * (a - d - shear * b), d + shear * b)


def check_alphabets():
    rng = Random(9137)
    identity = (1, 0, 0, 1)
    matrix_units = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    positive = ((1, 1, 1, 2), (2, 1, 1, 1))
    alphabets = [(), (identity,), (identity,) * 4, matrix_units, positive]
    for _ in range(20):
        entries = [tuple(rng.randint(-3, 3) for _ in range(4)) for _ in range(4)]
        shear = rng.choice((-3, -1, 1, 2))
        alphabets.extend([
            tuple((a, 0, 0, a) for a, _, _, _ in entries),
            tuple(conjugate_upper(a, b, d, shear) for a, b, _, d in entries),
            tuple((a, b, b, d) for a, b, _, d in entries),
            tuple(entries),
        ])
    counts = Counter(check_alphabet(alphabet) for alphabet in alphabets)
    assert set(counts) == {None, 1, 2}
    return counts[None], counts[1], counts[2]


def literal_packet(left, right, helper, kind, edge=(1, 2)):
    # The four head rows charge each zero state once when the retained endpoints differ.
    u, v = edge
    rows = [(u, -v, h) for h in (left, right)] + [(-u, v, h) for h in (left, right)]
    rows.append((left, right, helper) if kind == 'A' else (-left, -right, helper))
    assert all(len(set(map(abs, clause))) == 3 for clause in rows)
    return CyclePacket(edge, left, right, (helper,), tuple(rows))


def literal_cycle_histogram(kinds):
    edges = [(11 + i, 11 + (i + 1) % 4) for i in range(4)]
    # Keep the type on each retained edge fixed when the private cycle is permuted.
    available = {'A': iter(edges[::2]), 'B': iter(edges[1::2])}
    packets = [literal_packet(3 + i, 3 + (i + 1) % 4, 7 + i, kind, next(available[kind]))
               for i, kind in enumerate(kinds)]
    core = [(a, b, h) for i, (u, v) in enumerate(edges) for a, b in ((u, -v), (-u, v))
            for h in (15 + i, -15 - i)]
    cycle = CountedClauseCycle(core, packets)
    assert cycle.trace_witness is not None and len(cycle.trace_witness[0]) == 2
    rows = [row for packet in packets for row in packet.rows]
    core_word = dict.fromkeys(cycle.core.variables, 0)
    histogram = Counter()
    for labels in product((0, 1), repeat=8):
        word = core_word | dict(zip(range(3, 11), labels))
        histogram[sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in rows)] += 1
    ordered_product = cycle.suffixes(core_word)[0]
    assert dict(polynomial_counts(ordered_product[0] + ordered_product[3], cycle.digit)) == dict(histogram)
    return histogram


def check_literal_packets():
    digit = 12
    alphabet = []
    evaluations = 0
    for kind in ('A', 'B'):
        packet = LocalTransfer(literal_packet(3, 4, 5, kind), digit)
        alphabet.extend(packet.matrices)
        assert all(matrix[1] == matrix[2] for matrix in packet.matrices)
        for x in (Fraction(1, 8), Fraction(1, 2), Fraction(2, 3), 1 << digit):
            equal = (1 + x, 2, 2, 2) if kind == 'A' else (2, 2, 2, 1 + x)
            different = (x*x*equal[0], x*equal[1], x*equal[2], equal[3])
            for (u, v, left, right), losses in packet.costs.items():
                expected = different if u ^ v else equal
                assert sum(x**d for d in losses) == expected[2 * left + right]
                evaluations += 1
            # Conditioning on the retained edge changes the relative weights of the two diagonal states.
            assert different[0] * equal[3] != different[3] * equal[0]
            if x == 1 << digit:
                assert packet.matrices == (equal, different)
    assert check_alphabet(tuple(alphabet)) == 2
    alternating = literal_cycle_histogram('ABAB')
    grouped = literal_cycle_histogram('AABB')
    difference = {d: alternating[d] - grouped[d] for d in alternating.keys() | grouped.keys()}
    assert {d: v for d, v in difference.items() if v} == {0: -16, 1: 32, 2: -16}
    assert sum(alternating.values()) == sum(grouped.values()) == 256
    return evaluations, sum(alternating.values()) + sum(grouped.values())


if __name__ == '__main__':
    print('Alphabets with no witness, shortest length one, shortest length two:', check_alphabets())
    print('Literal packet evaluations and four-packet hidden assignments:', check_literal_packets())
