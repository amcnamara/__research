"""Exact cut-range comparisons, hidden row-group recovery, and a spectral SDP certificate."""

from fractions import Fraction
from itertools import combinations, product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def bilinear(matrix, x, y):
    return sum(a * dot(row, y) for a, row in zip(x, matrix))


def check_range():
    checks = 0
    for n in range(2, 6):
        words = list(product((1, -1), repeat=n))
        for seed in range(12):
            entries = {(i, j): ((7*i + 5*j + 2*i*j + seed*(i+1)) % 7)-3
                       for i, j in combinations(range(n), 2)}
            matrix = [[entries.get((min(i, j), max(i, j)), 0) for j in range(n)] for i in range(n)]
            energies = [bilinear(matrix, x, x) for x in words]
            rectangular = max(sum(abs(dot(row, x)) for row in matrix) for x in words)
            osc = max(energies) - min(energies)
            assert rectangular <= osc <= 2*rectangular
            checks += len(words)
    # H H^T=4I makes +/-[0 H/2; H^T/2 0] bounded above by I.
    h = [[(-1) ** ((i & j).bit_count()) for j in range(4)] for i in range(4)]
    assert all(dot(x,y) == 4*int(i == j) for i,x in enumerate(h) for j,y in enumerate(h))
    vals = [bilinear(h, u, v) for u in product((1,-1), repeat=4)
            for v in product((1,-1), repeat=4)]
    assert max(vals)-min(vals) == 16
    return checks


def check_incidence():
    checks = 0
    for count in range(4):
        for fill in product((-5, 0, 2), repeat=3):
            row = (1,)*count + fill  # units twice the matrix entries
            values = [abs(dot(row, s)) for s in product((1,-1), repeat=len(row))]
            assert Fraction(sum(values), 2*len(values)) >= Fraction(count, 4)
            checks += 1
    return checks


def pair_matrix(n, clauses):
    a = [[0]*n for _ in range(n)]
    for scope, literal in clauses:
        for p, q in combinations(range(3), 2):
            i, j = scope[p], scope[q]
            a[i][j] += literal[p] * literal[q]
            a[j][i] = a[i][j]
    return a


def compare_rows(a, i, j):
    return min((sum(abs(x-sign*y) for x,y in zip(a[i], a[j])), sign) for sign in (1,-1))


def components(a, threshold):
    remaining = set(range(len(a)))
    groups, signs = [], {}
    while remaining:
        root = min(remaining)
        remaining.remove(root)
        group, queue = [root], [root]
        signs[root] = 1
        while queue:
            i = queue.pop()
            for j in list(remaining):
                distance, orientation = compare_rows(a, i, j)
                if distance <= threshold:
                    signs[j] = signs[i] * orientation
                    queue.append(j)
                    group.append(j)
                    remaining.remove(j)
        groups.append(sorted(group))
    return groups, signs


def check_hidden_groups():
    hidden = (2,0,3,1,1,3,0,2,2,0,3,1)
    gauge = (1,-1,-1,1,-1,1,-1,1,-1,1,1,1)
    n = len(gauge)
    groups = [[i for i, v in enumerate(hidden) if v == group] for group in range(4)]
    clauses = []
    for tri in combinations(range(4), 3):
        for scope in product(*(groups[g] for g in tri)):
            clauses.append((scope, tuple(gauge[i] for i in scope)))
    ideal = pair_matrix(n, clauses)
    for j in range(4):
        scope = (j, j+4, j+8)
        clauses.append((scope, tuple(gauge[i] * (-1 if i == j else 1) for i in scope)))
    a = pair_matrix(n, clauses)
    # Find the applicable partition by enumerating actual row distances.
    candidates = sorted({0} | {compare_rows(a, i, j)[0] for i, j in combinations(range(n), 2)})
    recovered = []
    for threshold in candidates:
        bags, switches = components(a, threshold)
        if sorted(bags) == sorted(groups):
            recovered.append((bags, switches))
    assert recovered
    bags, switches = recovered[0]
    assert all(len({gauge[i] * switches[i] for i in group}) == 1 for group in bags)
    coeff = {(p,q): sum(a[i][j] * switches[i]*switches[j] for i in g for j in bags[q])
             for p,g in enumerate(bags) for q in range(p+1, len(bags))}
    winner = min(product((1,-1), repeat=len(bags)),
                 key=lambda s: sum(b * s[p]*s[q] for (p,q),b in coeff.items()))
    lift = {i: winner[p]*switches[i] for p,g in enumerate(bags) for i in g}
    chosen = tuple(lift[i] for i in range(n))
    best = min(bilinear(a, w, w) for w in product((1,-1), repeat=n))
    tau = max(sum(abs(x-y) for x,y in zip(row, ref)) for row,ref in zip(a,ideal))
    assert bilinear(a, chosen, chosen) - best <= 2*n*tau
    for w in (chosen, (1,)*n):
        raw = sum(len({w[i]*s for i,s in zip(scope, signs)}) == 1 for scope,signs in clauses)
        assert 8*raw == 2*len(clauses) + bilinear(a, w, w)
    return len(clauses), 2**n, (bilinear(a, chosen, chosen)-best)//8


if __name__ == "__main__":
    print("range words, residual row inequalities, printed triples, source assignments, excess loss:",
          check_range(), check_incidence(), *check_hidden_groups())
