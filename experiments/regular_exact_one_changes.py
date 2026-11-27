"""Exact finite checks for unit circuits and the scaled-TU marked-word hull."""

from fractions import Fraction as F
from itertools import combinations, product


def echelon(rows):
    a = [list(map(F, row)) for row in rows]
    pivots = []
    for j in range(len(a[0]) if a else 0):
        i = len(pivots)
        at = next((h for h in range(i, len(a)) if a[h][j]), None)
        if at is None:
            continue
        a[i], a[at] = a[at], a[i]
        a[i] = [v / a[i][j] for v in a[i]]
        for h, row in enumerate(a):
            if h != i and row[j]:
                a[h] = [v - row[j] * w for v, w in zip(row, a[i])]
        pivots.append(j)
    return a[:len(pivots)], pivots


def determinant(a):
    if not a:
        return 1
    return sum((-1)**j * v * determinant([row[:j]+row[j+1:] for row in a[1:]])
               for j, v in enumerate(a[0]) if v)


def normalized(rows):
    a, basis = echelon(rows)
    size = len(a[0])
    neighbors = [[] for _ in range(size)]
    for i, b in enumerate(basis):
        for j, v in enumerate(a[i]):
            if j != b and v:
                neighbors[b].append((j, 1 / abs(v)))
                neighbors[j].append((b, abs(v)))
    scales = {}
    for root in range(size):
        if root in scales:
            continue
        scales[root] = F(1)
        stack = [root]
        while stack:
            i = stack.pop()
            for j, ratio in neighbors[i]:
                target = scales[i] * ratio
                if j not in scales:
                    scales[j] = target
                    stack.append(j)
                assert scales[j] == target
    u = [[v * scales[j] / scales[b] for j, v in enumerate(row)]
         for row, b in zip(a, basis)]
    # Every minor of the nonbasis block is a maximal replacement determinant.
    assert all(abs(determinant([[row[j] for j in js] for row in u])) <= 1
               for js in combinations(range(size), len(basis)))
    return scales, u


def dot(row, x):
    return sum(a * b for a, b in zip(row, x))


def four_rows():
    labels = 'GDASTUV'
    rows = ['GST', 'DTU', 'AVT', 'AVU']
    a = [[1 if i == row[0] else -int(i in row[1:]) for i in labels] for row in rows]
    scales, u = normalized(a)
    assert [scales[j] / scales[0] for j in range(len(labels))] == [1, 2, 1, 1, 1, 1, 1]
    seed = set('GDA')
    words = []
    for x in product((0, 1), repeat=len(labels)):
        true = seed ^ {s for s, flag in zip(labels, x) if flag}
        actual = all(len(true.intersection(row)) == 1 for row in rows)
        factored = all(sum(row[j]*x[j] for j in range(len(x)) if scales[j] == s) == 0
                       for s in set(scales.values()) for row in u)
        assert actual == factored == all(dot(row, x) == 0 for row in a)
        if actual:
            words.append(x)
    assert len(words) == 4
    assert all(not x[labels.index('D')] for x in words)
    assert any(x[labels.index('G')] for x in words)
    assert all(dot(row, [2 if i in seed else 1 for i in labels]) == 0 for row in a)
    return len(words)


def unit_components():
    # Exhaust every three-variable exact-one owner row on four eligible false sites
    # and two owners, in every distinct three-row subformula.
    triples = [(d, x, y) for d in range(2) for x, y in combinations(range(2, 6), 2)]
    cases = 0
    for rows in combinations(triples, 3):
        a = [[int(j == d) - int(j in (x, y)) for j in range(6)] for d, x, y in rows]
        for bits in product((0, 1), repeat=6):
            if not all(dot(r, bits) == 0 for r in a):
                continue
            components = [{j} for j in range(6) if bits[j]]
            for d, x, y in rows:
                if bits[d]:
                    q = x if bits[x] else y
                    s = next(c for c in components if d in c)
                    t = next(c for c in components if q in c)
                    if s is not t:
                        components.remove(t)
                        s.update(t)
            for c in components:
                indices = sorted(c)
                restriction = [[row[j] for j in indices] for row in a]
                assert all(sum(row) == 0 for row in restriction)
                assert len(echelon(restriction)[1]) == len(indices)-1
            cases += 1
    return cases


def tripartite(n):
    names = [(side, i, j) for side in ('D', 'X', 'Y') for i, j in product(range(n), repeat=2)]
    rows = []
    for u, v, w in product(range(n), repeat=3):
        owner = ('D', u, w)
        opts = {('X', u, v), ('Y', v, w)}
        rows.append([int(var == owner) - int(var in opts) for var in names])
    independent = len(names) - len(echelon(rows)[1])
    assert independent == 3*n-1
    # Basis of all potential differences projects into the kernel.
    for i in range(3*n):
        edge = {'D': (0, 2*n), 'X': (0, n), 'Y': (n, 2*n)}
        z = [int(edge[t][1]+k == i)-int(edge[t][0]+j == i) for t, j, k in names]
        assert all(dot(row, z) == 0 for row in rows)
    return independent


def private(bits):
    x, y, z = bits
    return tuple(F(a, 2) for a in (1-x+y-z, 1-x-y+z, 1+x-y-z))


def gates(a, b, c, d, e):
    return [(a,b,c), (b,c,d), (a,c,e)]


def double_cross():
    words = []
    for a,b,c,d,e,h,i,j in product((0, 1), repeat=8):
        stages = gates(a,b,c,d,e) + gates(d,e,h,i,j)
        fillings = [private(row) for row in stages]
        if not all(k in (0,1) for p in fillings for k in p):
            continue
        for (x,y,z), (p,q,r) in zip(stages, fillings):
            assert x+p+q == y+q+r == z+r+p == 1
        assert (a,b) == (d,e) == (i,j)
        words.append((a,b))
    assert sorted(words) == list(product((0, 1), repeat=2))
    # Hold the four exterior wires fixed; independently vary both middle
    # segments and the second crossover's internal middle wire over Q.
    for d,e,h in product(range(-2, 3), repeat=3):
        for (x,y,z) in gates(0,0,0,d,e) + gates(d,e,h,0,0):
            p,q,r = private((x,y,z))
            assert x+p+q == y+q+r == z+r+p == 1
    directions = [(1,0), (0,1), (-1,1), (-1,-1)]
    assert all(determinant([u,v]) != 0 for u,v in combinations(directions, 2))
    return len(words)


if __name__ == '__main__':
    print('Four-row native source:', four_rows(), 'words; all 128 candidates compared to the hull factors')
    print('Positive unit-circuit decompositions:', unit_components(), 'word–formula pairs')
    print('Tripartite real nullities:', [tripartite(n) for n in (2,3,4)])
    print('Double crossover:', double_cross(), 'unique words; 125 exterior-fixed real variations and six minor pairs')
