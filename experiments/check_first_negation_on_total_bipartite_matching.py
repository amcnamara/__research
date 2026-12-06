"""Literal graph checks for removing a shared NOT from a total matching circuit."""

from itertools import combinations, permutations, product
from math import isqrt
from random import Random

from check_shared_negations_on_matching_products import dual_output, negations, pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from kleene_matching_on_partial_permissions import augmenting_matcher


def rook_placements(side):
    """All partial matchings, grouped by the number of disjoint edges."""
    groups = [[] for _ in range(side + 1)]
    for size in range(side + 1):
        for rows in combinations(range(side), size):
            for cols in permutations(range(side), size):
                mask = sum(1 << (r * side + c) for r, c in zip(rows, cols))
                unused_rows = tuple(i for i in range(side) if i not in rows)
                unused_cols = tuple(i for i in range(side) if i not in cols)
                groups[size].append((mask, unused_rows, unused_cols))
    return groups


def max_ranks(side, groups):
    """Independent exhaustive rank oracle by upward closure of individual matchings."""
    ranks = bytearray(1 << (side * side))
    for size, placements in enumerate(groups):
        for mask, _, _ in placements:
            ranks[mask] = size
    for bit in range(side * side):
        edge = 1 << bit
        for start in range(0, len(ranks), 2 * edge):
            for lower in range(start, start + edge):
                upper = lower | edge
                ranks[upper] = max(ranks[upper], ranks[lower])
    return ranks


def put_matrix(word, side, rows, cols):
    """Place the input into the named square submatrix of a side-by-side adjacency table."""
    if len(rows) != len(cols):
        raise ValueError("expected equally many row and column names")
    result = 0
    while word:
        bit = word & -word
        i, j = divmod(bit.bit_length() - 1, len(cols))
        result |= 1 << (side * rows[i] + cols[j])
        word ^= bit
    return result


def install(old, side, unmatched_rows, unmatched_cols, free, m):
    held = sum(1 << (side * i + j) for i, j in zip(unmatched_rows[m:], unmatched_cols[m:]))
    return old | held | put_matrix(free, side, unmatched_rows[:m], unmatched_cols[:m])


def direct_sum(blocks, reserve=0):
    """Write every edge of the disjoint blocks and of the universal added row/column pairs."""
    old_side = sum(side for side, _ in blocks)
    side = old_side + reserve
    graph = 0
    offset = 0
    for width, word in blocks:
        vertices = range(offset, offset + width)
        graph |= put_matrix(word, side, vertices, vertices)
        offset += width
    added_cols = ((1 << reserve) - 1) << old_side
    for row in range(side):
        cols = added_cols if row < old_side else (1 << side) - 1
        graph |= cols << (row * side)
    return side, graph


def rank_by_augmentation(side, graph):
    """Compute a maximum matching directly on the final numbered graph."""
    column_mask = (1 << side) - 1
    rows = [(graph >> (side * i)) & column_mask for i in range(side)]
    owner = [-1] * side

    def augment(row, seen):
        possible = rows[row]
        while possible:
            edge = possible & -possible
            possible ^= edge
            col = edge.bit_length() - 1
            if col not in seen:
                seen.add(col)
                if owner[col] == -1 or augment(owner[col], seen):
                    owner[col] = row
                    return True
        return False

    return sum(augment(row, set()) for row in range(side))


def all_installed_ranks():
    cases = maximal_choices = positive = 0
    rank_tables = [[0]]
    for side in range(1, 5):
        groups = rook_placements(side)
        ranks = max_ranks(side, groups)
        rank_tables.append(ranks)
        for old, rank in enumerate(ranks):
            for matching, rows, cols in groups[rank]:
                if matching & old != matching:
                    continue
                maximal_choices += 1
                for m in range(1, len(rows) + 1):
                    for free, value in enumerate(rank_tables[m]):
                        graph = install(old, side, rows, cols, free, m)
                        assert graph & old == old
                        assert ranks[graph] == side - m + value
                        positive += value == m
                        cases += 1
    return cases, maximal_choices, positive


def absorber_check():
    m = k = 2
    ranks = max_ranks(2, rook_placements(2))
    cases = bad_restrictions = good_restrictions = 0
    for x, y, z in product(range(16), repeat=3):
        blocks = [(m, x), (m, y)] + [(k, z)] * m
        side, graph = direct_sum(blocks, m)
        deficiency = side - rank_by_augmentation(side, graph)
        expected = (m - ranks[x]) + (m - ranks[y]) + m * (k - ranks[z])
        assert deficiency == max(0, expected - m)
        if x == 15 and ranks[z] == k - 1:
            assert deficiency == m - ranks[y]
            bad_restrictions += 1
        if y == 0 and ranks[z] == k:
            assert deficiency == m - ranks[x]
            good_restrictions += 1
        cases += 1
    # With one copy, Z having a single missing matching edge does not consume both universal pairs.
    side, graph = direct_sum([(2, 15), (2, 1), (2, 1)], reserve=2)
    assert ranks[1] == 1 and rank_by_augmentation(side, graph) == side
    return cases, bad_restrictions, good_restrictions, (side, ranks[1])


def actual_first_gate():
    m, k = 2, 3
    side = m + k
    circuit = Circuit(side * side)
    edge = m * side + m
    first = circuit.gate(1, (edge,))
    inverted = [circuit.gate(1, (i,)) for i in range(circuit.inputs)]
    output = dual_output(circuit, augmenting_matcher(side), list(range(circuit.inputs)), inverted)
    assert negations(circuit)[0] == first
    fixed = []
    labels = []
    first_values = []
    for value, z in ((0, 1), (1, (1 << 1) | (1 << 5) | (1 << 6))):
        assert int(rank_by_augmentation(k, z) == k) == value
        for free in range(1 << (m * m)):
            if value:
                _, graph = direct_sum([(m, free), (k, z)])
            else:
                filled = install(z, k, (1, 2), (1, 2), free, m)
                _, graph = direct_sum([(m, 15), (k, filled)])
            labels.append(int(rank_by_augmentation(m, free) == m))
            assert (rank_by_augmentation(side, graph) == side) == labels[-1]
            fixed.append(graph)
            first_values.append(value)
    signals = circuit.evaluate(pack(fixed, circuit.inputs), (1 << len(fixed)) - 1)
    assert signals[first] == pack(first_values, 1)[0]
    assert signals[output] == pack(labels, 1)[0]
    return len(fixed), len(circuit.gates), len(negations(circuit))


def recurrence_sizes():
    tested = 0
    for initial in (2, 3, 7, 16, 71, 256, 4096):
        m = initial
        for level in range(65):
            assert m <= 12 * (1 << level) * initial
            delta = isqrt(initial * m - 1) + 1
            k = m + delta
            q = delta + 1
            assert 1 <= q < k and 3 * q * q >= initial * k
            m += k
            tested += 1
    return tested


def overlapping_frozen_edges():
    # The dead block can still have edges on both sides of a maximum matching's unmatched sets.
    side = 5
    rng = Random(31980)
    cases = cross_edges = 0
    for _ in range(256):
        rank = rng.choice((1, 2, 3))
        rows = list(range(side))
        cols = list(range(side))
        rng.shuffle(rows)
        rng.shuffle(cols)
        cover_rows = set(rows[:1])
        cover_cols = set(cols[1:rank])
        z = sum(1 << (side * rows[i] + cols[i]) for i in range(rank))
        for i, j in product(range(side), repeat=2):
            if (i in cover_rows or j in cover_cols) and rng.randrange(2):
                z |= 1 << (side * i + j)
                cross_edges += (i in rows[rank:]) != (j in cols[rank:])
        assert rank_by_augmentation(side, z) == rank
        for m in range(1, side - rank + 1):
            free = rng.getrandbits(m * m)
            whole = install(z, side, rows[rank:], cols[rank:], free, m)
            assert rank_by_augmentation(side, whole) == side - m + rank_by_augmentation(m, free)
            cases += 1
    assert cross_edges > 0
    return cases, cross_edges


if __name__ == "__main__":
    print("installed graphs, maximum witness choices, perfect fills", all_installed_ranks(), flush=True)
    print("absorber ranks, both restrictions and inadequate-copy control", absorber_check(), flush=True)
    print("actual first-wire tests, gate count, NOT count", actual_first_gate(), flush=True)
    print("side recurrences and overlap cases", recurrence_sizes(), overlapping_frozen_edges())
