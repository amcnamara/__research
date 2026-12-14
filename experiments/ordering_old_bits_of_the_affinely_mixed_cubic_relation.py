"""Recover a two-plane and all later ordered bits from one hidden chart.

Coordinates are packed over F2 as in the single-map reader.  No activation
list, input transformation, vertex order or old assignment is supplied.
"""
from dataclasses import dataclass
from itertools import permutations
from math import comb

from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, combine, contract, derived, dot, on_cubics, recover, row_at,
    solver, support, values,
)


def pair_tensor(chart):
    """Represent a tensor in the public first-row basis, last factor packed."""
    N = chart.N
    first, second = chart.layers
    dual = [combine(first.directions, first.image.solve(1 << j))
            for j in range(len(first.rows))]
    basis = [f >> (N+1) for f in first.rows]
    rows = [sum(contract(f >> (N+1), N, d) << (N*j)
                for j, d in enumerate(dual)) for f in second.rows]
    return basis, Span(rows).basis


def ordered(chart):
    """Output an arbitrary basis for the first plane, then exact lines."""
    N, X = chart.N, list(chart.variables)
    pairs, rows = pair_tensor(chart)
    dual = solver(N, X)
    probes = [dual.solve(1 << j) for j in range(len(X))]
    cells = range(len(pairs))
    lines = []
    while len(X) > 2:
        # Intersection, not projection: discard all tails outside X.
        inside = Span(X)
        rows = derived(rows, (sum(inside.residue(row_at(s, N, j)) << (N*j)
                                  for j in cells) for s in rows))
        if len(rows) != comb(len(X), 3):
            raise ValueError("wrong tensor dimension")
        # First-factor support of the restricted tensor.
        A = Span(sum(dot(row_at(s, N, j), v) << j for j in cells)
                 for s in rows for v in probes).basis
        if len(A) != comb(len(X)-1, 2):
            raise ValueError("wrong pair support")
        span = Span(rows)
        line = list(X)
        for a in A:
            line = derived(line, (span.residue(sum(v << (N*j) for j in bits(a)))
                                  for v in line))
        last, = line
        prefix = support(N, [combine(pairs, a) for a in A])
        if len(prefix)+1 != len(X) or not Span(prefix).residue(last):
            raise ValueError("pair support missed the prefix")
        lines.append(last)
        X = prefix
    return X + lines[::-1]


def orders(first):
    a, b = first[:2]
    for x, y in permutations((a, b, a ^ b), 2):
        yield [x, y] + list(first[2:])


def change(chart, relation, order):
    """Re-express all cubics by degree-three interpolation in new variables."""
    n = chart.n
    masks, rows = relation
    span = Span(chart.variables)
    inverse = solver(n, [span.solve(c) for c in order])
    if inverse.null:
        raise ValueError("singular old coordinate change")
    images = {}
    for m in masks:
        image = values(rows, on_cubics(masks, inverse.solve(m)))
        u = m
        while u:
            u = (u-1) & m
            image ^= images[u]
        images[m] = image
    return inverse, tuple(sum(((images[m] >> i) & 1) << j
                              for j, m in enumerate(masks))
                          for i in range(len(rows)))


def windows(n, masks, rows, width):
    """Return a spanning list of local equations, or None on a proper span."""
    if not 1 <= width <= n:
        raise ValueError("invalid width")
    spaces, flat = [], []
    for start in range(n-width+1):
        window = ((1 << width)-1) << start
        outer = sum(1 << j for j, m in enumerate(masks) if m & ~window)
        local = derived(rows, (f & outer for f in rows))
        spaces.append(local)
        flat.extend(local)
    if len(Span(flat).pivots) == len(Span(rows).pivots):
        return spaces
    return None


def trace(masks, spaces, width):
    """Ordinary ordered elimination. Retain one prefix per suffix state."""
    states = {0: 0}
    for j in range(width-1+len(spaces)):
        start = j-width+1
        new = {}
        for word in states.values():
            for b in (0, 1):
                v = word | (b << j)
                if start >= 0 and values(spaces[start], on_cubics(masks, v)):
                    continue
                new[v >> max(0, start+1)] = v
        states = new
        if not states:
            return None
    return next(iter(states.values()))


@dataclass
class Decision:
    answer: str
    word: int | None
    order: list | None
    orientations: int


def interval(chart, width):
    first = ordered(chart)
    relation = chart.cubics()
    masks, _ = relation
    for k, order in enumerate(orders(first), 1):
        inverse, rows = change(chart, relation, order)
        spaces = windows(chart.n, masks, rows, width)
        if spaces is None:
            continue
        v = trace(masks, spaces, width)
        if v is None:
            return Decision("NO", None, order, k)
        return Decision("YES", chart.lift(inverse.solve(v)), order, k)
    return Decision("OPEN", None, None, 6)


def interval_word(N, rows, width):
    """Promise reader. Complexity polynomial in the input and 2**width."""
    return interval(recover(N, rows), width)
