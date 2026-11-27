"""Exact real-span rounding, ternary interval codes and signed XOR controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

from compact_incidence_modes import rref
from pair_list_moments import dot, inverse, matmul, matvec, transpose


def whiten(a, uniform=False):
    n, d = len(a), len(a[0])
    _, indices = rref(transpose(a), n)
    assert len(indices) == d
    p = [Q(1, n) if uniform else Q(int(i in indices), d) for i in range(n)]
    rounds = 0
    while True:
        m = [[sum(p[i]*a[i][j]*a[i][k] for i in range(n)) for k in range(d)] for j in range(d)]
        inv = inverse(m)
        leverages = [dot(v, matvec(inv, v)) for v in a]
        if uniform or max(leverages) <= 2*d:
            break
        chosen = leverages.index(max(leverages))
        p = [v*(1-Q(1, 4*d)) for v in p]
        p[chosen] += Q(1, 4*d)
        rounds += 1
    l = [[Q(i == j) for j in range(d)] for i in range(d)]
    diagonal = []
    for j in range(d):
        diagonal.append(m[j][j]-sum(l[j][s]**2*diagonal[s] for s in range(j)))
        for i in range(j+1, d):
            l[i][j] = (m[i][j]-sum(l[i][s]*l[j][s]*diagonal[s] for s in range(j)))/diagonal[j]
    h = []
    cap = max(leverages) if uniform else 2*d
    for q in diagonal:
        scale = Q(1)
        while scale**2 < cap*q:
            scale *= 2
        while scale**2 >= 4*cap*q:
            scale /= 2
        assert cap*q <= scale**2 < 4*cap*q
        h.append(scale)
    inv_l = inverse(l)
    v = [[x/s for x, s in zip(matvec(inv_l, row), h)] for row in a]
    assert all(dot(row, row) <= 1 for row in v)
    return v, l, h, rounds


def products(v, prefix):
    parts = []
    for row in v:
        x, y = Q(1), Q(0)
        for coeff, z in zip(row, prefix):
            x, y = x-y*coeff*z, y+x*coeff*z
        parts.append((x, y))
    return parts


def moments(v, prefix):
    dim = len(v[0])
    result = [Q(1)]
    for row, (x, y) in zip(v, products(v, prefix)):
        result.extend((prefix[j]*y if j < len(prefix) else row[j]*x)/2 for j in range(dim))
    result.extend(prefix[i]*prefix[j] if j < len(prefix) else 0
                  for i, j in combinations(range(dim), 2))
    return result


def compress(samples, target):
    # Prune affine dependences to obtain a basic solution for the same target.
    while True:
        points = [v for _, _, v in samples]
        rows, piv = rref(transpose(points), len(points))
        free = next((i for i in range(len(points)) if i not in piv), None)
        if free is None:
            break
        relation = [Q(0)]*len(points)
        relation[free] = Q(1)
        for j, k in enumerate(piv):
            relation[k] = -rows[j][free]
        step = min(p/c for (_, p, _), c in zip(samples, relation) if c > 0)
        samples = [(s, p-step*c, v) for (s, p, v), c in zip(samples, relation) if p > step*c]
    assert all(sum(p*v[i] for _, p, v in samples) == t for i, t in enumerate(target))
    assert len(samples) <= len(target)
    return samples


def support(v):
    target = moments(v, ())
    samples = [((), Q(1), target)]
    removed = 0
    for _ in v[0]:
        split = [(z+(s,), p/2, moments(v, z+(s,))) for z, p, _ in samples for s in (-1, 1)]
        samples = compress(split, target)
        removed += len(split)-len(samples)
    return [(z, p) for z, p, _ in samples], removed


def thresholds(scores):
    edges = sorted(set([-1, 1]+scores))
    law = []
    for a, b in zip(edges, edges[1:]):
        word = tuple(1 if s >= b else -1 for s in scores)
        law.append((word, Q(b-a, 2)))
    assert all(sum(word[i]*mass for word, mass in law) == s for i, s in enumerate(scores))
    return law


def library_control(a, coefficients):
    n, d = len(a), len(a[0])
    v, l, h, rounds = whiten(a)
    signs, removed = support(v)
    rows = {z: thresholds([y/2 for x, y in products(v, z)]) for z, _ in signs}
    words = {tuple(s*b for b in e) for law in rows.values() for e, _ in law for s in (-1, 1)}
    cases = 0
    for c in coefficients:
        w = matvec(a, c)
        if not any(w) or max(map(abs, w)) > 1:
            continue
        u = [a*b for a, b in zip(h, matvec(transpose(l), c))]
        assert matvec(v, u) == w and dot(u, u) <= 8*d
        normalizer = sum(p*abs(dot(u, z)) for z, p in signs)
        assert normalizer**2 <= dot(u, u)
        numerator = [Q(0)]*n
        total = 0
        for z, p in signs:
            value = dot(u, z)
            for e, mass in rows[z]:
                actual = tuple((1 if value >= 0 else -1)*s for s in e)
                assert actual in words
                weight = p*abs(value)*mass/normalizer
                total += weight
                for i, b in enumerate(actual):
                    numerator[i] += weight*b
        assert total == 1
        assert numerator == [Q(wi)/(2*normalizer) for wi in w]
        if all(abs(wi) == 1 for wi in w):
            assert max(dot(w, e) for e in words) >= Q(n)/(2*normalizer)
        cases += 1
    return cases, rounds, removed, len(words)


def interval_control(q):
    intervals = [(i, j) for i in range(q) for j in range(i+1, q+1) if j-i < q]
    clauses, equations, anchor = [], [], (q//3, 2*q//3)
    def table(scope, allowed):
        verified = []
        for bad in product(range(2), repeat=3):
            if bad not in allowed:
                clauses.append((scope, bad))
                verified.append(bad)
        assert len(verified) == 5 and len(set(scope)) == 3
    for i, j in intervals:
        if j-i == 1:
            continue
        mid = (i+j)//2
        scope = ((i, mid), (mid, j), (i, j))
        table(scope, {(0, 0, 0), (1, 0, 1), (0, 1, 1)})
        equations.append([int(k == scope[0])+int(k == scope[1])-int(k == scope[2])
                          for k in intervals]+[0])
    scope = ((0, anchor[0]), anchor, (anchor[1], q))
    table(scope, {(1, 0, 0), (0, 1, 0), (0, 0, 1)})
    equations.append([int(k in scope) for k in intervals]+[1])
    degree = Counter(k for scope, _ in clauses for k in scope)
    assert max(degree.values()) <= 30
    assert len(rref(equations, len(intervals))[1]) == len(intervals)-q+1
    a = [[2*int(i <= x < j)-1 for x in range(q)] for i, j in intervals]
    assert len(rref(a, q)[1]) == q
    found = 0
    for bits in product(range(2), repeat=q):
        values = {(i, j): sum(bits[i:j]) for i, j in intervals}
        if any(x > 1 for x in values.values()):
            continue
        good = all(tuple(values[k] for k in scope) != bad for scope, bad in clauses)
        assert good == (sum(bits) == 1)
        found += good
    assert found == q
    return a, len(clauses), max(degree.values())


def parity_controls():
    count = 0
    for n in (4, 5, 7, 8):
        images = set()
        for w in range(1 << n):
            b = sum((sum((w >> ((i+j) % n)) & 1 for j in range(3)) % 2) << i for i in range(n))
            assert b not in images
            images.add(b)
            count += 1
        assert len(images) == 1 << n
    for charge in (0, 1):
        valid = [tuple(2*b-1 for b in p) for p in product(range(2), repeat=3) if sum(p) % 2 == charge]
        assert len(rref([[1]+list(p) for p in valid], 4)[1]) == 4
        assert all(sum(p[i] for p in valid) == 0 for i in range(3))
        for size in (1, 2):
            for sites in combinations(range(3), size):
                coefficient = sum(p[sites[0]]*(p[sites[1]] if size == 2 else 1) for p in valid)
                assert coefficient == 0
    return count


def psd(a):
    rows = [[Q(v) for v in row] for row in a]
    for j in range(len(a)):
        diag = rows[j][j]
        if diag < 0 or (diag == 0 and any(rows[j][j+1:])):
            return False
        if diag:
            for i in range(j+1, len(a)):
                for k in range(j+1, len(a)):
                    rows[i][k] -= rows[i][j]*rows[j][k]/diag
    return True


def nae_spectrum(q):
    n, D = 3*q, q+1
    gauge = [(-1 if i % 3 == 2 else 1) for i in range(n)]
    triples = [(i, q+j, 2*q+k) for i in range(q)
               for j, k in product([*range(q), i], repeat=2)]
    b = [[gauge[i] if i in test else 0 for i in range(n)] for test in triples]
    assert len(b) == q*D**2
    a = [[gauge[i]*v for v in ((1, 0), (0, 1), (-1, -1))[i//q]] for i in range(n)]
    proj = matmul(matmul(a, inverse(matmul(transpose(a), a))), transpose(a))
    ell = n*max(proj[i][i] for i in range(n))
    assert ell == 2 and len(rref(b, n)[1]) == n-2
    gram = matmul(transpose(b), b)
    tau = Q(D**2, 2)
    assert psd([[gram[i][j]-tau*(int(i == j)-proj[i][j]) for j in range(n)] for i in range(n)])
    v, _, _, _ = whiten(a, True)
    samples, _ = support(v)
    library = {tuple(s*b for b in e) for z, _ in samples
               for e, _ in thresholds([y/2 for _, y in products(v, z)]) for s in (-1, 1)}
    solutions = 0
    minimum = n
    for w in product((-1, 1), repeat=n):
        # Compress duplicate proper OR pairs only for scoring these words.
        if any(abs(gauge[i]*w[i]+gauge[j]*w[j]+gauge[k]*w[k]) == 3
               for i, j, k in set(triples)):
            continue
        norms = [sum(gauge[i]*w[i] for i in range(c*q, (c+1)*q)) for c in range(3)]
        projected_norm = sum(z*z for z in norms)/Q(q) - Q(sum(norms)**2, n)
        assert projected_norm >= n-Q(len(b))/tau
        best = max(dot(w, e) for e in library)
        assert best >= 0 and 16*ell*best**2 >= n*projected_norm
        solutions += 1
        minimum = min(minimum, best)
    return n, 2*len(triples), len(library), solutions, minimum


if __name__ == "__main__":
    for q in (6, 12):
        rows, clauses, degree = interval_control(q)
        print("interval positions, sites, clauses, maximum occurrence:", q, len(rows), clauses, degree)
        if q == 6:
            states = [[int(i == j) for i in range(q)] for j in range(q)]
            print("actual interval targets, updates, pruned prefixes, words:", library_control(rows, states))
    # A smaller orbit table exercises the entire rounding map on sign vertices
    # and on convex combinations of them, while the design stress case forces updates.
    a = [[1, -1, -1, -1], [-1, 1, -1, -1], [-1, -1, 1, -1], [-1, -1, -1, 1],
         [1, 1, -1, -1], [-1, 1, 1, -1], [1, 1, 1, -1]]
    cs = [[Q(x, 4) for x in c] for c in product(range(5), repeat=4) if sum(c) == 4]
    print("categorical targets, determinant updates, pruned prefixes, listed words:", library_control(a, cs))
    a = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [19, 0, 0], [0, 12, -3], [0, 1, 4]]
    cs = [[Q(x, 19) for x in c] for c in product(range(-1, 2), repeat=3)]
    result = library_control(a, cs)
    assert result[1] > 0
    print("skew targets, determinant updates, pruned prefixes, listed words:", result)
    print("distinct cyclic parity right-hand sides:", parity_controls())
    for q in (3, 4):
        print("spectral sites, proper clauses, listed words, solutions, minimum best signed agreement:",
              nae_spectrum(q))
