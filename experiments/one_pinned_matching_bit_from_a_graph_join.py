"""Compile a SAT readout into one raw bit of a conditioned matching explanation."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

from affine_evidence_on_four_lift_explanations import ExplanationCharts
from check_vertex_covers_in_four_row_explanations import graph_lift


def occurrence_graph(clauses):
    literals = [v for row in clauses for v in row]
    if not clauses or any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row
                          for row in clauses):
        raise ValueError("expected a nonempty proper ternary formula")
    edges = [(i, j) for i, j in combinations(range(len(literals)), 2)
             if i//3 == j//3 or literals[i] == -literals[j]]
    return len(literals), edges


def joined_graph(n, edges, copies, competitors):
    """Clone each occurrence independently and join all clones to all competitors."""
    first = copies * n
    expanded = [(copies*i+a, copies*j+b) for i, j in edges
                for a in range(copies) for b in range(copies)]
    expanded.extend((v, w) for v in range(first) for w in range(first, first+competitors))
    return first+competitors, expanded, first


def pinned_readout(n, edges, distinguished, seed=0):
    received, _, pins, _ = graph_lift(n, edges, seed)
    partner = {v: w for pair in received.fibers for v, w in (pair, pair[::-1])}
    g = next(i for i, edge in enumerate(edges) if distinguished in edge)
    position = edges[g].index(distinguished)
    reference = pins[3*g+position][0][0]
    root = pins[3*g+2][0][0]
    return received, pins + [((partner[root],), (), 1)], partner[reference]


def compile_readout(clauses, seed=0):
    n, edges = occurrence_graph(clauses)
    b = n + 8
    return pinned_readout(*joined_graph(n, edges, b, b*len(clauses)-3), seed)


def independent_partition(n, edges, weight):
    """Exact reference for small original graphs, without constructing the clone sets."""
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    @lru_cache(None)
    def count(mask):
        if not mask:
            return 1
        bit = mask & -mask
        rest = mask ^ bit
        return count(rest) + weight*count(rest & ~neighbors[bit.bit_length()-1])
    return count((1 << n)-1)


def readout_probability(n, edges, copies, competitors):
    z = independent_partition(n, edges, (1 << copies)-1)
    return Fraction(1 << (competitors-1), z + (1 << competitors)-1)


def controls():
    native = printed = 0
    for n, edges in [(2, [(0, 1)]), (3, [(0, 1), (1, 2)]),
                     (3, [(0, 1), (0, 2), (1, 2)])]:
        for copies, other in ((1, 1), (1, 2), (2, 1)):
            received, pins, name = pinned_readout(*joined_graph(n, edges, copies, other))
            source = ExplanationCharts(received, pins)
            selected = ExplanationCharts(received, pins + [((name,), (), 0)])
            p = readout_probability(n, edges, copies, other)
            assert Fraction(selected.raw_count, source.raw_count) == p
            assert Fraction(selected.list_count, source.list_count) == p
            native += 1
            printed += received.size
    # One formula forbids all eight assignments, the other repeats its first row.
    no = [tuple(sign*j for j, sign in enumerate(signs, 1))
          for signs in product((-1, 1), repeat=3)]
    yes = no[:-1] + no[:1]
    probabilities = []
    for clauses, satisfiable in ((yes, True), (no, False)):
        witnesses = [word for word in range(8) if all(
            any(((word >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in row) for row in clauses)]
        assert bool(witnesses) == satisfiable
        n, edges = occurrence_graph(clauses)
        b = n + 8
        p = readout_probability(n, edges, b, b*len(clauses)-3)
        assert p <= Fraction(1, 14) if satisfiable else p >= Fraction(16, 33)
        probabilities.append(float(p))
    return native, printed, probabilities


if __name__ == "__main__":
    cases, rows, probabilities = controls()
    print("literal joined graphs and signed clauses", cases, rows)
    print("eight-clause YES and NO reference probabilities", *probabilities)
