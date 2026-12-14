"""Local consistency of public block distributions with no given candidate.

All labels are old CRT labels after the known change of coordinates.
The moving-defect sampler below returns exact probabilities on a queried set.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def forms(bits):
    x, y, z = bits
    return (x, y, z, (x + y + z) % 15, (x - y - z) % 15, (-x + y - z) % 15, (-x - y + z) % 15)


def triple_support(forbidden, pins=None):
    """A necessary test on seven marginals, using the real overlap equalities
    only to propagate zeros. Reduce to one representative per direction.
    """
    pins = pins or {}
    signs = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    domain = [set((pins[i],) if i in pins else (0, 1)) for i in range(3)]
    domain += [set(range(15)) for _ in signs]
    for p in forbidden:
        for i, s in enumerate(signs):
            if abs(sum((2 * v - 1) * t for v, t in zip(p, s))) == 3:
                domain[i + 3].discard(forms(p)[i + 3])
    triples = list(combinations(range(7), 3))
    allowed = {}
    for t in triples:
        i, j, k = t
        values = product(*(domain[a] for a in t))
        if i < 3 <= j and signs[j - 3][i] == signs[k - 3][i]:
            values = {
                (x, b, c) for x, b, c in values if (2 * signs[j - 3][i] * x - b - c) % 15 == 0
            }
        allowed[t] = set(values)
    while True:
        pairs = {}
        for t, entries in allowed.items():
            for a, b in combinations(range(3), 2):
                key = (t[a], t[b])
                table = {(r[a], r[b]) for r in entries}
                if key in pairs:
                    pairs[key] &= table
                else:
                    pairs[key] = table
        more = False
        for (i, j, k), entries in allowed.items():
            new = {
                (a, b, c)
                for a, b, c in entries
                if (a, b) in pairs[i, j] and (a, c) in pairs[i, k] and (b, c) in pairs[j, k]
            }
            more |= len(new) < len(entries)
            allowed[i, j, k] = new
        if not more:
            return allowed, pairs


def unpack(r):
    """Halving modulo 15 is multiplication by 8."""
    a, b, c = r
    return (8 * (a + b) % 15, 8 * (a + c) % 15, -8 * (b + c) % 15)


def parity_fixture(m, sign=0):
    """A split-edge binary Tseitin challenge. Public switch has name 1.
    A bipartite cubic circulant suffices for small finite controls.
    """
    edges = [(i, m + (i + j) % m) for i in range(m) for j in range(3)]
    a, b = edges.pop()
    edges.extend([(a, 2 * m), (b, 2 * m)])
    g = {i: {} for i in range(2 * m + 1)}
    for j, (a, b) in enumerate(edges, 2):
        g[a][b] = g[b][a] = j
    incident = [tuple(sorted(d.values())) for d in g.values()]
    incident[-1] = (1, *incident[-1])
    clauses = []
    for i, t in enumerate(incident):
        charge = sign * int(i == 2 * m)
        for bits in product(range(2), repeat=3):
            if sum(bits) % 2 != charge:
                clauses.append(tuple(-name if bit else name for name, bit in zip(t, bits)))
    return g, clauses


def components(g, cut):
    todo = set(g)
    out = []
    while todo:
        group = {todo.pop()}
        frontier = list(group)
        while frontier:
            a = frontier.pop()
            for b, e in g[a].items():
                if e not in cut and b in todo:
                    group.add(b)
                    todo.remove(b)
                    frontier.append(b)
        out.append(group)
    return sorted(out, key=len, reverse=True)


def local_law(g, requested, mark, sign, defect=None):
    """Exact marginals by balancing the components left after deleting the
    requested edges. A cleaned-out parity has the same number of lifts in
    every surviving cell. The expanded table may be exponentially large.
    """
    ends = {}
    for a in g:
        for b, e in g[a].items():
            ends[e] = (a, b)
    cut = sorted(set(requested) - {1})
    parts = components(g, cut)
    if 2 * len(parts[0]) <= len(g):
        raise ValueError("no unique giant")
    if defect is None:
        defect = min(parts[0])
    if defect not in parts[0]:
        raise ValueError("sink outside giant")
    belong = {a: j for j, part in enumerate(parts) for a in part}
    target = 0
    if mark != sign:
        target = (1 << belong[max(g)]) ^ (1 << belong[defect])
    shifts = []
    for e in cut:
        u, v = ends[e]
        shifts.append((1 << belong[u]) ^ (1 << belong[v]))
    law = Counter()
    for mask in range(1 << len(cut)):
        residual = target
        for i, t in enumerate(shifts):
            if (mask >> i) & 1:
                residual ^= t
        if not residual:
            x = {1: mark, **{e: (mask >> i) & 1 for i, e in enumerate(cut)}}
            law[tuple(x[e] for e in requested)] = 1
    assert law
    return Counter({r: Fraction(a, len(law)) for r, a in law.items()})


def old_law(g, scope, mark, sign):
    """Labels are in the same outer order as the public receiver.
    Each scope entry gives its signed terms and constant modulo fifteen.
    """
    variables = sorted({abs(i) for row, b in scope for i in row})
    src = local_law(g, variables, mark, sign)
    law = Counter()
    for point, p in src.items():
        x = dict(zip(variables, point))
        word = tuple((sum(x[t] if t > 0 else 1 - x[-t] for t in row) + b) % 15 for row, b in scope)
        assert all(word)
        law[word] += p
    return law
