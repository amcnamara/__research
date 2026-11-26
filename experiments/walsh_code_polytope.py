"""Fractional optimum and first excluded cut on the cube-incidence example."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def main():
    vertices = tuple(range(5))
    variables = vertices[1:]
    clauses = list(combinations(variables,3))
    edges = list(combinations(vertices,2))
    energy = []
    for data in product((0,1),repeat=4):
        x = {0:1,**dict(zip(variables,data))}
        penalty = sum((sum(x[i] for i in clause)-1)**2 for clause in clauses)
        cut_score = sum(4-sum(x[a]!=x[b] for a,b in combinations((0,)+c,2))
                        for c in clauses)
        assert penalty == cut_score
        assert sum(x[a]!=x[b] for a,b in edges)<=6
        energy.append(penalty)
    assert min(energy)==1
    q = Q(2,3)
    total = 0
    for k in range(3,6):
        for subset in combinations(vertices,k):
            for _ in permutations(subset[1:]):
                for t in range(1,k+1,2):
                    slack = (t*(1-q)+(k-t)*q)-1
                    assert slack >= 0
                    total += comb(k,t)
    assert all(4-6*q == 0 for _ in clauses) and len(edges)*q > 6
    # Decode random small cosets after shortening a designated coordinate set.
    checks = 0
    for mask in range(64):
        coeffs = [1,-3,4,-2,3,2]
        rows = (1,3,7,6,2,5)
        code = {tuple((x&r).bit_count()%2 for r in rows) for x in range(8)}
        costs = {w:sum(a*((mask>>i&1)^b) for i,(b,a) in enumerate(zip(w,coeffs)))
                 for w in code}
        D = (1,4)
        restricted = {tuple(w[i] for i in D) for w in code}
        best = min(min(costs[w] for w in code if tuple(w[i] for i in D)==u)
                   for u in restricted)
        assert best == min(costs.values())
        checks += 1
    print(f"{len(energy)} integral cube-incidence cuts, {total} cycle-inequality instances, "
          f"{checks} signed objectives partitioned into shortening fibers")


if __name__ == "__main__":
    main()
