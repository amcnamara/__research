"""Exact qutrit Gram-only, orthogonality-graph and native pentagon checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def inner(v, w):
    # Integer real/imaginary parts of the complex inner product.
    real = sum(a*c+b*d for (a, b), (c, d) in zip(v, w))
    imag = sum(a*d-b*c for (a, b), (c, d) in zip(v, w))
    return real, imag


def squared_overlap(v, w):
    a, b = inner(v, w)
    return F(a*a+b*b, inner(v, v)[0]*inner(w, w)[0])


def basis_data(gram):
    """Coordinates of all original columns in a subset of the original columns."""
    n = len(gram)
    m = [list(map(F, row)) for row in gram]
    pivots = []
    for j in range(n):
        i = len(pivots)
        k = next((k for k in range(i, n) if m[k][j]), None)
        if k is None:
            continue
        m[i], m[k] = m[k], m[i]
        m[i] = [a/m[i][j] for a in m[i]]
        for k in range(n):
            if k != i and m[k][j]:
                m[k] = [a-m[k][j]*b for a, b in zip(m[k], m[i])]
        pivots.append(j)
    return pivots, list(zip(*m[:len(pivots)]))


def color_graph(g):
    n = len(g)
    if max(map(len, g), default=0) <= 2:
        c = []
        for i, adj in enumerate(g):
            taken = {c[j] for j in adj if j < i}
            c.append(next(k for k in range(3) if k not in taken))
        return c
    u = next(i for i in range(n) if len(g[i]) >= 3)
    left = g[u]
    right = set(range(n)) - left - {u}
    cross = [i for i in left if g[i] & right]
    if len(cross) > 1:
        return None
    c = {u: 0}
    if cross:
        c[cross[0]] = 1
    for group, palette in [(left, (1, 2)), (right, (0, 2))]:
        if any(len(group & g[i]) > 1 for i in group):
            return None
        for i in sorted(group):
            if i not in c:
                others = {c[j] for j in group & g[i] if j in c}
                c[i] = next(k for k in palette if k not in others)
    if any(c[i] == c[j] for i in range(n) for j in g[i]):
        return None
    return [c[i] for i in range(n)]


def from_means(gram, mu):
    allowed = {F(-1), F(-1, 3), F(1, 3), F(1)}
    if set(mu)-allowed:
        return None
    reps, ids, graph = [], {}, []
    for i, v in enumerate(mu):
        if abs(v) == 1:
            if any(gram[i][j] != v*w for j, w in enumerate(mu)):
                return None
            continue
        overlaps = [(1+27*v*mu[j]*gram[i][j])/4 for j in reps]
        if any(not 0 <= a <= 1 for a in overlaps):
            return None
        if 1 in overlaps:
            ids[i] = overlaps.index(1)
            continue
        k = len(reps)
        ids[i] = k
        graph.append({j for j, a in enumerate(overlaps) if not a})
        for j in graph[k]:
            graph[j].add(k)
        reps.append(i)
    for i, j in combinations(ids, 2):
        a = (1+27*mu[i]*mu[j]*gram[i][j])/4
        if not 0 <= a <= 1 or (a == 1) != (ids[i] == ids[j]) or (a == 0) != (ids[j] in graph[ids[i]]):
            return None
    color = color_graph(graph)
    if color is None:
        return None
    return [tuple(int(v) if abs(v) == 1 else int(3*v)*(1-2*(color[ids[i]] == k))
                  for i, v in enumerate(mu)) for k in range(3)]


def gram_of(rays, sites):
    raw = [[squared_overlap(a, b) for a in rays] for b in rays]
    mu = [F(sign, 3 if ray is not None else 1) for ray, sign in sites]
    gram = [[mu[i]*mu[j] if a is None or b is None else s*t*(4*raw[a][b]-1)/3
             for j, (b, t) in enumerate(sites)] for i, (a, s) in enumerate(sites)]
    return gram, mu


def contexts(rays, sites, words):
    checked = 0
    mean_loss = 0
    for size in (1, 2, 3):
        for indices in combinations(range(len(sites)), size):
            rs = {sites[i][0] for i in indices} - {None}
            if any(squared_overlap(rays[a], rays[b]) not in (0, 1) for a, b in combinations(rs, 2)):
                continue
            atoms = list(rs)+[None]*(3-len(rs))
            expected = Counter(tuple(-s if a is not None and a == hit else s
                                     for a, s in (sites[i] for i in indices)) for hit in atoms)
            got = Counter(tuple(w[i] for i in indices) for w in words)
            assert got == expected
            checked += 1
            if size == 3:
                for twist in product((1, -1), repeat=3):
                    mean_loss += F(sum(weight for word, weight in expected.items()
                                       if len({a*b for a,b in zip(word, twist)}) == 1), 3)
    return checked, mean_loss


def real(v):
    return tuple((x, 0) for x in v)


def run_fixture(rays, include_scalars, rng):
    # Remove projectively equivalent input vectors before naming site copies.
    unique = []
    for a in rays:
        if not any(squared_overlap(a, b) == 1 for b in unique):
            unique.append(a)
    sites = [(i, rng.choice((-1, 1))) for i in range(len(unique))]
    sites += [(i, -sites[i][1]) for i in range(min(len(unique), 3))]
    if include_scalars:
        sites += [(None, -1), (None, 1)]
    rng.shuffle(sites)
    gram, mu = gram_of(unique, sites)
    pivots, co = basis_data(gram)
    assert len(pivots) == 5
    # Test all 4^5 trace branches, without a matrix factorization.
    found = 0
    candidates = []
    for labels in product((-3, -1, 1, 3), repeat=len(pivots)):
        means = [sum(a*b for a, b in zip(coef, labels))/3 for coef in co]
        words = from_means(gram, means)
        if words is not None:
            candidates.extend(words)
            if means == mu:
                found, mean_loss = contexts(unique, sites, words)
    assert found and candidates
    # A genuinely asymmetric collection of signed native rows. Include every
    # supported passing row, and an input-dependent mix of imperfect ones.
    perfect, noisy = [], []
    for indices in combinations(range(len(sites)), 3):
        rs = {sites[i][0] for i in indices}-{None}
        if any(squared_overlap(unique[a], unique[b]) for a, b in combinations(rs, 2)):
            continue
        for t in (0, 1, 2, 3):
            p = F(1, 4)*(1+sum((-1 if ((t >> a) ^ (t >> b)) & 1 else 1)
                                  *gram[indices[a]][indices[b]] for a,b in combinations(range(3),2)))
            if not p:
                perfect.append((indices, t, p))
            if rng.randrange(3) == 0:
                noisy.append((indices, t, p))
    def minimum(rows):
        return min(sum(len({w[i]*(-1 if t >> k & 1 else 1) for k, i in enumerate(ids)}) == 1
                       for ids, t, p in rows) for w in candidates)
    assert minimum(perfect) == 0 and minimum(noisy) <= sum(p for i, t, p in noisy)
    return found, len(perfect), len(noisy), len(candidates)//3


def state_pentagon():
    rs = [real(a) for a in ((1,0,0),(0,1,0),(1,0,1),(1,1,-1),(0,1,1))]
    axes = [squared_overlap(real((1,1,0)), r) for r in rs]
    assert sum(axes) == F(13, 6)
    assert all((not squared_overlap(rs[i], rs[j])) == ((j-i)%5 in (1,4))
               for i,j in combinations(range(5),2))
    base = gram_of(rs, [(i,1) for i in range(5)])[0]
    with_scalar = gram_of(rs, [(i,1) for i in range(5)]+[(None,1)])[0]
    assert len(basis_data(base)[0]) == 5 and len(basis_data(with_scalar)[0]) == 6
    opt = 10
    for w in range(1 << 10):
        count = 0
        for j in range(5):
            vals = [(w >> j)&1, (w >> ((j+1)%5))&1, (w >> (5+j))&1]
            count += (len(set(vals)) == 1)+(vals[0] == vals[1] == 1-vals[2])
        assert count == sum(((w >> j) ^ (w >> ((j+1)%5)))&1 == 0 for j in range(5))
        opt = min(opt, count)
    assert opt == 1 and 5-2*sum(axes) == F(2,3)
    return rs


if __name__ == '__main__':
    rng = Random(51291)
    std = [real(e) for e in ((1,0,0), (0,1,0), (0,0,1))]
    real_fans = std+[real(v) for v in ((0,1,2), (0,-2,1), (1,3,0), (-3,1,0))]
    complex_fan = std + [real((0,1,1)), real((0,1,-1)),
                         ((0,0),(1,0),(0,1)), ((0,0),(1,0),(0,-1))]
    # J-I is nonsingular and traceless. The rotations (reflections) below
    # fix its diagonal symmetry axis (1,1,1), producing orthonormal frames.
    smooth = std[:]
    for axis in ((1,1,-2),(1,2,-3),(1,3,-4)):
        norm = sum(x*x for x in axis)
        smooth += [real(tuple(norm*(i == j)-2*axis[i]*axis[j] for i in range(3))) for j in range(3)]
    for rs, scalars in ((state_pentagon(), False), (smooth, True), (real_fans, True), (complex_fan, True)):
        print('contexts, perfect rows, noisy rows, trace lists:', run_fixture(rs, scalars, rng))
    print('pentagon: 1024 native words, classical optimum 1, trace mean 5/3, pure-state mean 2/3')
