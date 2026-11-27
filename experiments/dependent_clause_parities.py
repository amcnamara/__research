"""Exact controls for the raw clause-label and conditional affine search theorems."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def dot(x, y):
    return (x & y).bit_count() % 2


def walsh(values):
    values = list(values)
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2 * stride):
            for i in range(start, start + stride):
                x, y = values[i], values[i + stride]
                values[i], values[i + stride] = x + y, x - y
        stride *= 2
    return [Q(x, len(values)) for x in values]


def flats(n):
    zero_spaces = {frozenset({0})}
    new = zero_spaces
    while new:
        larger = {span | frozenset(x ^ v for x in span)
                  for span in new for v in range(1 << n) if v not in span}
        new = larger - zero_spaces
        zero_spaces |= new
    return sorted({frozenset(v ^ t for v in span)
                   for span in zero_spaces for t in range(1 << n)},
                  key=lambda space: (len(space), sorted(space)))


def project(x, scope):
    return sum(((x >> v) & 1) << i for i, v in enumerate(scope))


def loss(x, clauses):
    return sum(project(x, scope) == bad for scope, bad in clauses)


def local_checks():
    for flat in flats(3):
        assert sum(map(abs, walsh([int(x in flat) for x in range(8)]))) == 1
    cases = 0
    for a, f in product([Q(0), Q(1, 7), Q(1, 2), Q(9, 10)], range(8)):
        weight = [a if z == f else 1 for z in range(8)]
        for x in range(8):
            assert weight[x] == a + (1 - a) * sum(dot(x ^ f, u) for u in range(1, 8)) / 4
        assert sum(map(abs, walsh(weight))) == (7 - 3*a) / 4
        if a:
            assert sum(map(abs, walsh([1/Q(v) for v in weight]))) == 1/a
        cases += 1
    return cases


def forest_checks():
    # A path, a star, and two clause nodes sharing a parent at the second level.
    patterns = [((0, 1, 2), (2, 3, 4), (4, 5, 6)),
                ((0, 1, 2), (0, 3, 4), (0, 5, 6)),
                ((0, 1, 2), (1, 3, 4), (1, 5, 6), (2, 7, 8))]
    cases = 0
    for scopes in patterns:
        n = max(max(scope) for scope in scopes) + 1
        for seed, (numer, denom) in product(range(16), [(0, 1), (1, 2)]):
            choices = [(3*seed + i*i + (seed >> (i % 3))) % 8 for i in range(len(scopes))]
            clauses = list(zip(scopes, choices))
            violations = [loss(x, clauses) for x in range(1 << n)]
            g = [numer**v * denom**(len(clauses)-v) for v in violations]
            norm = sum(map(abs, walsh(g))) / denom**len(clauses)
            assert norm**4 >= ((3-Q(numer, denom))/2)**len(clauses)
            if numer:
                extra = ((0, 1, 3), seed % 8)
                new = [val * (numer if project(x, extra[0]) == extra[1] else denom)
                       for x, val in enumerate(g)]
                assert sum(map(abs, walsh(new))) / denom**(len(clauses)+1) >= norm*Q(numer, denom)
            cases += 1
    return cases


def adaptive_labels():
    # Three clauses on a common scope. The first mask changes both the processing
    # order and whether extra balanced hyperplanes are used on each later clause.
    a = Q(1, 2)
    corners = (0, 1, 2)
    def labels(f, extra):
        skip = a - extra
        terms = [(skip, frozenset(range(8)))]
        for u in range(1, 8):
            good = frozenset(x for x in range(8) if dot(x ^ f, u))
            terms.append(((1-a)/4 + extra/7, good))
            if extra:
                terms.append((extra/7, frozenset(range(8))-good))
        total = sum(weight for weight, _ in terms)
        return [(w/total, flat) for w, flat in terms]
    families = {(f, e): labels(f, e) for f in corners for e in (Q(0), a/2)}
    observed = Counter()
    def walk(path, left, space, probability):
        if not left:
            for x in space:
                observed[x] += probability
            return
        f = left[-1] if path % 2 else left[0]
        others = [g for g in left if g != f]
        for i, (w, flat) in enumerate(families[f, a/2 if path % 3 else Q(0)]):
            if space & flat:
                walk(i + 2*path + 1, others, space & flat, probability*w)
    walk(0, list(corners), frozenset(range(8)), Q(1))
    for x in range(8):
        assert observed[x] <= a**int(x in corners) / ((7-3*a)/4)**3

    # Compare the exact conflict-count distribution with the limited-moment bound.
    p = Q(1, 7)
    for j in (1, 7, 21):
        for s in (1, 2, 3):
            mu = j*p*p
            distribution = [comb(j, i) * (p*p)**i * (1-p*p)**(j-i) for i in range(j+1)]
            moment = sum(mass*(i-mu)**(2*s) for i, mass in enumerate(distribution))
            assert distribution[0] <= moment / mu**(2*s)
            assert moment <= 2*factorial(s)*Q(j, 2)**s
    # The same seven seeds serve all possible nonzero word-minus-corner patterns.
    perm = [[u for d in (1, 0) for u in range(1, 8) if dot(u, diff) == d]
            for diff in range(1, 8)]
    assert all(sorted(order) == list(range(1, 8)) for order in perm)
    assert sum(all(dot(diff, perm[diff-1][s]) for diff in range(1, 8)) for s in range(7)) == 4
    return len(observed)


def hidden_flat_checks():
    cells = flats(3)
    directions = [cell for cell in cells if 0 in cell]
    cases = 0
    for kappa in range(12):
        # Different clause signing / variable order, including repeated scopes.
        clauses = [(sc, (kappa*(2*i+1)+i*i) % 8) for i, sc in enumerate(
            [(0,1,2),(1,0,2),(1,2,0),(2,1,0),(2,0,1),(0,2,1)])]
        values = [loss(x, clauses) for x in range(8)]
        coeff = walsh(values)
        means = {c: Q(sum(values[x] for x in c), len(c)) for c in cells}
        # All compatible nested flats and reachable corners, before any selection.
        for a_space, g in product(cells, repeat=2):
            if not g <= a_space or means[a_space] <= means[g]:
                continue
            preserve = Q(0)
            for scope, bad in clauses:
                pa = {project(x, scope) for x in a_space}
                pg = {project(x, scope) for x in g}
                if bad not in pa:
                    continue
                proper_halves = {frozenset(v for v in pa if dot(u, v ^ bad))
                                 for u in range(1, 8)} - {frozenset()}
                assert len(proper_halves) == len(pa)-1
                if proper_halves:
                    preserve += Q(sum(pg <= h for h in proper_halves), len(pa)*len(proper_halves))
            assert preserve >= (means[a_space]-means[g])/7
            cases += 1
        # Check the weighted variant of the concentration-space optimization.
        for tau in (Q(1, 6), Q(1, 2), Q(1), Q(2)):
            rank = lambda space: len(space).bit_length()-1
            weight = lambda space: sum(abs(coeff[u]) for u in space if u)
            w = max(directions, key=lambda v: weight(v)-tau*rank(v))
            for g in cells:
                x0 = min(g)
                normals = frozenset(u for u in range(8) if all(dot(u,x ^ x0)==0 for x in g))
                assert weight(normals-w) <= tau*rank(normals)
                coarse = [x for x in range(8) if all(dot(u,x ^ x0)==0 for u in normals & w)]
                assert Q(sum(values[x] for x in coarse), len(coarse)) <= means[g]+tau*rank(normals)
    return cases


def bounded_independence_checks():
    # Seven clause points over GF(8), with irreducible polynomial x^3+x+1.
    def mul(x, y):
        value = 0
        for _ in range(3):
            if y & 1:
                value ^= x
            x <<= 1
            if x & 8:
                x ^= 11
            y >>= 1
        return value
    def trace(x):
        y = mul(x, x)
        return x ^ y ^ mul(y, y)
    assert {trace(x) for x in range(8)} == {0, 1}
    cases = 0
    for s in range(4):
        powers = {}
        for z in range(1, 8):
            odd = z
            for j in range(s):
                powers[z, j] = odd
                odd = mul(odd, mul(z, z))
        flags = []
        for coef in product(range(8), repeat=s):
            word = sum((sum(trace(mul(a, powers[z, j])) for j, a in enumerate(coef)) % 2)
                       << (z-1) for z in range(1, 8))
            flags.extend((word, word ^ 127))
        assert flags.count(127) >= 1
        for k in range(1, min(7, 2*s+1)+1):
            for subset in combinations(range(7), k):
                counts = Counter(project(w, subset) for w in flags)
                assert len(counts) == 2**k and len(set(counts.values())) == 1
                cases += 1
    for diff in range(1, 8):
        on = [Q(dot(diff, u), 4) for u in range(1, 8)]
        off = [Q(1, 28) if dot(diff, u) else Q(2, 7) for u in range(1, 8)]
        assert sum(on) == sum(off) == 1
        assert all((x+y)/2 == Q(1, 7) for x, y in zip(on, off))
    return cases


if __name__ == '__main__':
    print('single-clause spectral identities', local_checks())
    print('signed forest and deletion controls', forest_checks())
    print('words checked under adaptive reordering and changing labels', adaptive_labels())
    print('exact bounded-independence marginals', bounded_independence_checks())
    print('strictly improving nested-flat controls', hidden_flat_checks())
