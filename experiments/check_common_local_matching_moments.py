"""Exact joint local marginals of matching laws supported on distinct parity sectors.

A Bernoulli seed survives if neither endpoint of its edge meets another
selected edge. Thin all surviving edges independently with probability 1/2.
The experiment enumerates both random stages and solves the syndrome
corrections over the rationals.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm


def conflict_masks(edges):
    return tuple(sum(1 << j for j, e in enumerate(edges) if j != i and set(d) & set(e))
                 for i,d in enumerate(edges))


def seed_law(neighbors, tau):
    n = len(neighbors)
    full = 1 << n
    top, bottom = tau.numerator, tau.denominator
    survivors = Counter()
    for seeds in range(full):
        live = sum(1 << i for i in range(n) if seeds >> i & 1 and not seeds & neighbors[i])
        k = seeds.bit_count()
        survivors[live] += top**k*(bottom-top)**(n-k)
    weights = [0]*full
    for live, mass in survivors.items():
        each = mass << (n-live.bit_count())
        matching = live
        while True:
            weights[matching] += each
            if not matching:
                break
            matching = (matching-1) & live
    assert sum(survivors.values()) == bottom**n and sum(weights) == (2*bottom)**n
    return survivors, weights


def superset_sums(weights):
    sums = list(weights)
    for j in range((len(sums)-1).bit_length()):
        bit = 1 << j
        for mask in range(len(sums)):
            if not mask & bit:
                sums[mask] += sums[mask|bit]
    return sums


def positive_solve(rows, rhs):
    """Fraction-free elimination, checking every leading principal minor."""
    n = len(rhs)
    a = [list(row)+[v] for row,v in zip(rows,rhs,strict=True)]
    last = 1
    for k in range(n-1):
        pivot = a[k][k]
        assert pivot > 0
        for i in range(k+1,n):
            below = a[i][k]
            for j in range(k+1,n+1):
                v, rem = divmod(pivot*a[i][j]-below*a[k][j], last)
                assert rem == 0
                a[i][j] = v
        last = pivot
    assert a[-1][-2] > 0
    solution = [F(0)]*n
    for i in reversed(range(n)):
        solution[i] = (a[i][-1]-sum(a[i][j]*solution[j] for j in range(i+1,n)))/F(a[i][i])
    assert all(sum(w*x for w,x in zip(row,solution)) == v for row,v in zip(rows,rhs))
    return solution


def low_sets(n, degree):
    for d in range(degree+1):
        for vertices in combinations(range(n),d):
            yield sum(1 << v for v in vertices)


def check_fourier(rows, neighbors, survivors, weights, basis, tau, degree):
    n = len(neighbors)
    delta = max(row.bit_count() for row in neighbors)
    rho = tau*(1-tau)**delta
    total = sum(weights)
    seed_total = sum(survivors.values())
    checked = 0
    codes = [0]
    for parity in rows:
        codes += [mask ^ parity for mask in codes]
    assert len(set(codes)) == len(codes)
    ell = min(mask.bit_count() for mask in codes if mask)
    unions = {a|b for a in basis for b in basis}
    for code in codes[1:]:
        moments = superset_sums([mass*(-1)**((code & w).bit_count()%2)
                                 for w,mass in enumerate(weights)])
        for sites in unions:
            avoid = code & ~sites
            misses = sum(mass for x,mass in survivors.items() if not x & avoid)
            assert abs(moments[sites])*seed_total <= total*misses
            # Greedy distance-two packing has size >= |avoid|/(1+delta²).
            assert F(misses,seed_total)**(1+delta**2) <= (1-rho)**avoid.bit_count()
            checked += 1
    # Exact Parseval/inversion check on arbitrary signed coefficients.
    coeff = {a:(17*(j+1))%23-11 for j,a in enumerate(basis)}
    inversions = 0
    for live in survivors:
        relevant = [a for a in basis if a & live == a]
        # The +/- sign variable is 2*y_i-1; all monomial expansion terms are positive.
        fourier = {v:sum(F(coeff[a], 1 << a.bit_count()) for a in relevant if a & v == v)
                   for v in relevant}
        for t in relevant:
            rebuilt = (1 << t.bit_count())*sum((-1)**(v.bit_count()-t.bit_count())*value
                                                for v,value in fourier.items() if v & t == t)
            assert rebuilt == coeff[t]
            inversions += 1
    assert all(F(sum(mass for x,mass in survivors.items() if x & t == t), seed_total) >= rho**degree
               for t in basis)
    return ell, checked, inversions


def check_model(edges, rows, tau, degree=2):
    neighbors = conflict_masks(edges)
    n = len(edges)
    survivors, weights = seed_law(neighbors,tau)
    original = superset_sums(weights)
    basis = [t for t in low_sets(n,degree) if weights[t]]
    for t,w in enumerate(weights):
        assert bool(w) == all(not (t >> i & 1 and t & neighbor) for i,neighbor in enumerate(neighbors))
    ell, fourier_checks, inversions = check_fourier(rows,neighbors,survivors,weights,basis,tau,degree)
    syndromes = [sum(((x & row).bit_count()%2) << j for j,row in enumerate(rows))
                 for x in range(1 << n)]
    num_syndromes = 1 << len(rows)
    results = []
    for sector in range(num_syndromes):
        nu = [num_syndromes*w if syndrome == sector else 0 for w,syndrome in zip(weights,syndromes)]
        pinned = superset_sums(nu)
        gram = [[pinned[a|b] for b in basis] for a in basis]
        correction = positive_solve(gram,[original[a]-pinned[a] for a in basis])
        assert any(correction)
        scale = lcm(*(v.denominator for v in correction))
        coefficients = [int(x*scale) for x in correction]
        densities = {x:scale+sum(a for t,a in zip(basis,coefficients) if x & t == t)
                     for x,v in enumerate(nu) if v}
        least, largest = F(min(densities.values()),scale), F(max(densities.values()),scale)
        assert least >= F(1,2)
        corrected = [v*densities.get(x,0) for x,v in enumerate(nu)]
        assert sum(corrected) == sum(weights)*scale
        assert all(bool(v) == (weights[x] > 0 and syndromes[x] == sector)
                   for x,v in enumerate(corrected))
        # Direct complete pattern tables, including zero-valued assignments
        # and incompatible adjacent pairs. These checks do not use Gram rows.
        entries = 0
        for sites in low_sets(n,degree):
            actual, reference = Counter(), Counter()
            for x in range(1 << n):
                actual[x & sites] += corrected[x]
                reference[x & sites] += weights[x]*scale
            assert actual == reference
            entries += 1 << sites.bit_count()
        results.append((least,largest,entries))
    return ell,len(basis),fourier_checks,inversions,results


def main():
    # Genuine edge matchings: a three-edge path plus pairwise disjoint spare edges.
    n = 10
    edges = [(0,1),(1,2),(2,3)] + [(4+2*i,5+2*i) for i in range(n-3)]
    columns = (1,2,3,1,2,3,1,2,3,1)
    rows = tuple(sum(1 << i for i,c in enumerate(columns) if (c >> j) & 1) for j in range(2))
    for checks,tau in ((((1 << n)-1,),F(4,5)), (rows,F(9,10))):
        ell,dimension,characters,inversions,result = check_model(edges,checks,tau)
        print(f"{len(checks)} parity row(s), dual weight {ell}, {dimension} monomials, "
              f"{characters} Fourier/packing checks, {inversions} coefficient inversions")
        for sector,(small,large,entries) in enumerate(result):
            assert small > F(3,4) and large < 2
            down = (10**6*small).__floor__()
            up = (10**6*large).__ceil__()
            print(f"  syndrome {sector}: density in [{down}, {up}] / 1000000, "
                  f"{entries} exact marginal entries")
    # A weight-one parity pins an individual edge. Its two conditional laws
    # cannot both match the baseline positive probability of selecting it.
    _,weights = seed_law(conflict_masks(edges),F(4,5))
    selected = sum(v for x,v in enumerate(weights) if x & 1)
    assert 0 < selected < sum(weights)


if __name__ == "__main__":
    main()
