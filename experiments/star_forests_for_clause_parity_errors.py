"""Exact checks of the marked star law for proper ternary clauses."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


BIASES = ((F(8, 35), -1, -1), (F(39, 70), F(2, 3), F(2, 3)),
          (F(3, 14), F(2, 3), -F(2, 3)))
# Sites are two centers with respectively two and one leaves, and an unused site.
PARENT = {1: 0, 2: 0, 4: 3}
CENTERS = set(PARENT.values())
N = 6


def moment(a, b):
    return sum(w * p**a * lam**b for w, p, lam in BIASES)


def layout(marks):
    kind = []
    for i, m in enumerate(marks):
        if m == 0:
            kind.append(("single", i))
        elif i in CENTERS:
            kind.append(("center", i))
        elif i in PARENT and m == 1 and marks[PARENT[i]] != 0:
            kind.append(("leaf", PARENT[i]))
        else:
            kind.append(("dead", i))
    return kind


def conditional_moment(sites, types, signs):
    if any(types[i][0] == "dead" for i in sites):
        return 0
    gauge_counts = Counter(types[i][1] for i in sites if types[i][0] != "single")
    if any(k % 2 for k in gauge_counts.values()):
        return 0
    singles = sum(types[i][0] == "single" for i in sites)
    leaves = sum(types[i][0] == "leaf" for i in sites)
    factors = prod(signs[i] for i in sites if types[i][0] != "center")
    return factors * moment(singles, leaves)


def table_value(sites, types, signs):
    kinds = sorted(types[i][0] for i in sites)
    if kinds == ["single"]:
        return F(2, 7) * signs[sites[0]]
    if kinds == ["single", "single"]:
        return F(4, 7) * prod(signs[i] for i in sites)
    if kinds == ["leaf", "leaf"] and len({types[i][1] for i in sites}) == 1:
        return F(4, 7) * prod(signs[i] for i in sites)
    if kinds == ["center", "leaf", "single"]:
        center = next(i for i in sites if types[i][0] == "center")
        leaf = next(i for i in sites if types[i][0] == "leaf")
        if types[leaf][1] == center:
            return F(8, 21) * prod(signs[i] for i in sites if i != center)
    return 0


def subsets(sites):
    return [sub for k in range(1, len(sites) + 1) for sub in combinations(sites, k)]


def average_controls():
    assert sum(row[0] for row in BIASES) == 1
    assert [moment(i, j) for i, j in ((1, 0), (2, 0), (0, 2), (1, 1),
                                       (3, 0), (0, 1), (1, 2))] == [
        F(2, 7), F(4, 7), F(4, 7), F(8, 21), 0, 0, 0]
    rho = F(1, 32)
    prob = (F(1, 2), rho, F(1, 2) - rho)
    word = (1, -1, 1, -1, 1, -1)
    monomials = [s for k in (1, 2, 3) for s in combinations(range(N), k)]
    averaged = Counter()
    for marks in product(range(3), repeat=N):
        types = layout(marks)
        signs = [word[i] * word[h] if kind == "leaf" else word[i]
                 for i, (kind, h) in enumerate(types)]
        weight = prod(prob[m] for m in marks)
        for sites in monomials:
            direct = conditional_moment(sites, types, signs)
            assert direct == table_value(sites, types, signs)
            averaged[sites] += weight * direct

    edges = {frozenset((i, h)) for i, h in PARENT.items()}
    for sites in monomials:
        if len(sites) < 3:
            coefficient = F(1, 7)
            if len(sites) == 2 and all(i in PARENT for i in sites):
                if PARENT[sites[0]] == PARENT[sites[1]]:
                    coefficient += F(2, 7) * rho**2
        else:
            coefficient = F(2, 21) * rho * sum(e.issubset(sites) for e in edges)
        assert averaged[sites] == coefficient * prod(word[i] for i in sites)
    return 3**N * len(monomials)


def star_coverage(rows):
    codeg = Counter()
    for scope in rows:
        codeg.update(combinations(sorted(scope), 2))
    variables = sorted({v for pair in codeg for v in pair})
    favorite = {}
    for i in variables:
        options = [(w, v if i == u else u) for (u, v), w in codeg.items() if i in (u, v)]
        favorite[i] = max(options)
    weight = 0
    for roles in product(range(2), repeat=len(variables)):
        colors = dict(zip(variables, roles))
        weight += sum(w for i, (w, j) in favorite.items() if colors[i] and not colors[j])
    assert F(weight, 2**len(variables)) == F(sum(w for w, _ in favorite.values()), 4)
    return codeg


def signed_controls():
    scopes = [(0, i, j) for i, j in combinations(range(1, 8), 2)]
    corners = [f for f in product((-1, 1), repeat=3) if prod(f) == -1]
    formula = [(s, f) for s in scopes for f in corners]
    formula.append((scopes[0], (-1, -1, 1)))
    assert all(corner != (1, 1, 1) for _, corner in formula)
    occupied = {prod(f) for s, f in formula if s == scopes[0]}
    assert occupied == {-1, 1}  # Impossible to satisfy all preferred parities.
    unary, pair = Counter(), Counter()
    for s, f in formula:
        for i, v in zip(s, f):
            unary[i] += v
        for i, j in combinations(range(3), 2):
            pair[(s[i], s[j])] += f[i] * f[j]
    assert sum(map(abs, unary.values())) == sum(map(abs, pair.values())) == 3
    codeg = star_coverage([s for s, _ in formula])
    assert sum(codeg[0, i] for i in range(1, 8)) == 2 * len(formula)
    # Every clause of a fixed YES/NO replacement has the same host hypergraph.
    for copies in (4, 8):
        rows = list(combinations(range(8), 3)) * copies
        codeg = star_coverage(rows)
        assert F(8 * max(codeg.values()), len(rows)) == F(6, 7)


def sensitivity_controls():
    corners = list(product((-1, 1), repeat=3))
    count = 0
    for w in product((-1, 1), repeat=4):
        formula = [(scope, f) for j, scope in enumerate(combinations(range(4), 3))
                   for k, f in enumerate(corners) if tuple(w[i] for i in scope) != f
                   and (j + k) % 3 != 0]
        deg, err, critical, force = (Counter() for _ in range(4))
        for s, f in formula:
            z = [w[i] * v for i, v in zip(s, f)]
            for j, i in enumerate(s):
                deg[i] += 1
                err[i] += prod(z) == 1
                critical[i] += z[j] == -1 and z.count(-1) == 1
                force[i] += z[j] * (1 + sum(z) - z[j])
        assert all(force[i] == deg[i] - 4 * critical[i] - 2 * err[i] for i in range(len(w)))
        count += 1
    return count


if __name__ == "__main__":
    layouts = average_controls()
    signed_controls()
    sensitivity = sensitivity_controls()
    print(f"{layouts} marked monomial controls; all 41 mark averages; "
          f"one satisfiable inconsistent parity target with star coverage two; "
          f"both replacement types; {sensitivity} witness-sensitivity controls")
