"""Exact rank-four decoder controls. Only signed scopes and the Gram enter decoding."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def coordinates(gram, basis, site):
    """Project onto independent sites and test for zero residual in the PSD Gram."""
    n = len(basis)
    a = [[F(gram[i][j]) for j in basis] + [F(gram[i][site])] for i in basis]
    for k in range(n):
        pivot = next(t for t in range(k, n) if a[t][k])
        a[k], a[pivot] = a[pivot], a[k]
        a[k] = [x / a[k][k] for x in a[k]]
        for t in range(n):
            if t != k:
                a[t] = [x - a[t][k] * y for x, y in zip(a[t], a[k])]
    coeff = tuple(row[-1] for row in a)
    if sum(x * gram[i][site] for x, i in zip(coeff, basis)) == gram[site][site]:
        return coeff
    return None


def anchor(gram, sites):
    basis = []
    for i in sites:
        if coordinates(gram, basis, i) is None:
            basis.append(i)
    return basis


def lists(gram, sites):
    basis = anchor(gram, sites)
    coords = {i: coordinates(gram, basis, i) for i in sites}
    for signs in product((-1, 1), repeat=len(basis)):
        word = {i: sum(a * s for a, s in zip(c, signs)) for i, c in coords.items()}
        if all(abs(x) == 1 for x in word.values()):
            yield word


def sites_of(row):
    return tuple(abs(x) - 1 for x in row)


def score(rows, word):
    return sum(len({word[abs(x)-1] * (1 if x > 0 else -1) for x in row}) == 1
               for row in rows)


def decode(gram, rows):
    sites = set(range(len(gram)))
    basis = max((anchor(gram, sites_of(row)) for row in rows), key=len)
    if len(basis) < 3:
        edges = {i: [] for i in sites}
        for row in rows:
            for a, b in combinations(row, 2):
                i, j = abs(a)-1, abs(b)-1
                s = -1 if a*b > 0 else 1
                if gram[i][j] == s:
                    edges[i].append((j, s))
                    edges[j].append((i, s))
                    break
            else:
                raise ValueError("The planar branch requires perfect local data")
        word = {}
        for start in sites:
            if start in word:
                continue
            word[start] = 1
            stack = [start]
            while stack:
                i = stack.pop()
                for j, s in edges[i]:
                    if j not in word:
                        word[j] = word[i] * s
                        stack.append(j)
                    assert word[j] == word[i] * s
        return word
    inside = {i for i in sites if coordinates(gram, basis, i) is not None}
    outside = sites - inside
    if not outside:
        return min(lists(gram, sorted(sites)), key=lambda word: score(rows, word))
    assert len(anchor(gram, sorted(sites))) == 4
    adjacency = {i: set() for i in outside}
    for row in rows:
        part = set(sites_of(row)) & outside
        for i in part:
            adjacency[i].update(part)
    regions = []
    unseen = outside.copy()
    while unseen:
        component, stack = set(), [unseen.pop()]
        while stack:
            i = stack.pop()
            component.add(i)
            other = unseen & adjacency[i]
            stack.extend(other)
            unseen -= other
        tests = [row for row in rows if component.intersection(sites_of(row))]
        involved = component.union(*(sites_of(row) for row in tests))
        candidates = list(lists(gram, sorted(involved)))
        regions.append((involved & inside, tests, candidates))
    best, best_cost = None, len(rows)+1
    for initial in lists(gram, sorted(inside)):
        word = initial.copy()
        for shared, tests, candidates in regions:
            valid = (v for v in candidates if all(v[i] == initial[i] for i in shared))
            choice = min(valid, key=lambda v: score(tests, v), default=None)
            if choice is None:
                break
            word.update(choice)
        else:
            cost = score(rows, word)
            if cost < best_cost:
                best, best_cost = word, cost
    assert best is not None
    return best


def trace_loss(gram, rows):
    total = F(0)
    for row in rows:
        total += (1 + sum((1 if x*y > 0 else -1) * gram[abs(x)-1][abs(y)-1]
                          for x, y in combinations(row, 2))) / 4
    return total


def main():
    # Real symmetric 2-by-2 block, plus two real one-dimensional blocks.
    # Five coefficients are I, Z, X on the first block and the two scalar blocks.
    observable = [(0, 1, 0, -1, 1), (1, 0, 0, 1, -1), (-1, 0, 0, 1, -1),
                  (0, 0, 1, -1, 1), (0, 0, 1, 1, -1),
                  (0, F(3,5), F(4,5), -1, 1), (0, F(3,5), F(4,5), 1, -1)]
    def commute(a, b):
        return a[1]*b[2] == a[2]*b[1]
    for t, z, x, p, q in observable:
        assert t*t+z*z+x*x == 1 and t*z == t*x == 0 and p*p == q*q == 1
    gram = [[sum(F(h*u*v, 4) for h,u,v in zip((2,2,2,1,1), a, b))
             for b in observable] for a in observable]
    assert len(anchor(gram, range(7))) == 4
    assert not commute(observable[3], observable[5])
    scopes = [(1,2,3), (4,2,3), (6,2,3), (4,-5,2), (6,-7,2)]
    for row in scopes:
        assert all(commute(observable[i], observable[j]) for i,j in combinations(sites_of(row),2))
    assert trace_loss(gram, scopes) == 0 and score(scopes, decode(gram, scopes)) == 0
    rng = Random(38591)
    checked = 0
    for _ in range(180):
        rows = [tuple(rng.choice((-1,1))*s for s in row) for row in scopes]
        rng.shuffle(rows)
        assert score(rows, decode(gram, rows)) <= trace_loss(gram, rows)
        checked += 1
    diagonal = [(1,1,-1), (1,-1,1), (-1,1,1), (-1,-1,1)]
    g3 = [[F(sum(x*y for x,y in zip(a,b)),3) for b in diagonal] for a in diagonal]
    for rows in [[(1,2,3)], [(1,2,3),(-1,2,4)], [(1,2,3),(1,-2,4)]]:
        assert score(rows, decode(g3, rows)) <= trace_loss(g3,rows)
    # Gramian of four possibly noncommuting directions, with opposite sites in each test.
    planar = [(1,0),(-1,0),(0,1),(0,-1),(F(3,5),F(4,5))]
    g2 = [[sum(x*y for x,y in zip(a,b)) for b in planar] for a in planar]
    rows = [(1,2,5),(-3,-4,1),(4,3,-2)]
    assert score(rows, decode(g2, rows)) == 0
    # Finite-precision separation on the proposed rational six-site equality.
    anchors = [(F(1),0,0), (F(1,3),F(2,3),F(2,3)), (0,F(1),0)]
    weights = [(F(2,3),-1,F(4,3)), (0,1,F(-4,3)), (F(-1,2),F(3,2),-1)]
    targets = [(F(1,3),F(2,3),F(-2,3)), (F(1,3),F(-2,3),F(2,3)), (0,0,1)]
    for coeff, target in zip(weights, targets):
        assert tuple(sum(c*v[j] for c,v in zip(coeff, anchors)) for j in range(3)) == target
    residual_factor = 2 * sum(1 + sum(map(abs,c)) for c in weights)
    assert residual_factor == F(68,3)
    assert F(15,4*10000) + residual_factor / 100 < F(1,3) - F(1,20000)
    print(f"Rank-four example with two noncommuting components, {checked} imperfect signed test lists,"
          " three commuting controls and one planar control passed.")


if __name__ == "__main__":
    main()
