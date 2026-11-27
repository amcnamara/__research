"""Exact controls of disjoint opposite-pole tests and sign-orbit overlap."""
from fractions import Fraction as F
from itertools import product
from math import comb
from collections import Counter


def count_tests():
    # Three disjoint four-site groups. On one view each has its own switch,
    # and on another all share a switch. The split count need only decrease.
    tests = [(0,1,2,3), (4,5,6,7), (8,9,10,11)]
    counts = Counter()
    for word in product(range(2), repeat=12):
        outcomes = [(word[i] ^ word[j], 1 ^ word[k] ^ word[l]) for i,j,k,l in tests]
        bad = sum(a*b for a,b in outcomes)
        optimal = min(sum(a for a,b in outcomes), sum(b for a,b in outcomes))
        assert bad <= optimal
        counts[bad] += 1
    assert counts == {h: comb(3,h)*3**(3-h)*64 for h in range(4)}
    return sum(counts.values())


def incidence_mean():
    # Each color is a matching, but endpoints recur in different colors.
    edges = [(0,1,0,0,1), (2,3,0,1,0), (4,5,0,1,1),
             (0,2,1,0,1), (1,4,1,0,1), (3,5,1,1,1)]
    def conditional(prefix):
        means = []
        for color in (0,1):
            fixed = [0,0]
            free = [0,0]
            for j,k,i,p,sign in edges:
                if i != color:
                    continue
                if max(j,k) < len(prefix):
                    fixed[p] += prefix[j] ^ prefix[k] ^ sign
                else:
                    free[p] += 1
            means.append(F(sum(comb(free[0],a)*comb(free[1],b)*
                               min(fixed[0]+a,fixed[1]+b)
                               for a in range(free[0]+1) for b in range(free[1]+1)),
                           2**sum(free)))
        return sum(means)/len(edges)

    exact = {}
    for w in product(range(2),repeat=6):
        exact[w] = F(min(sum((w[j]^w[k]^sign) for j,k,i,p,sign in edges if left[i] == p)
                         for left in product(range(2),repeat=2)),len(edges))
    checks = 0
    for k in range(7):
        for prefix in product(range(2),repeat=k):
            mean = sum(x for w,x in exact.items() if w[:k] == prefix)/2**(6-k)
            assert conditional(prefix) == mean
            checks += 1
    degrees = [(1,2),(2,1)]
    deviation = sum(F(sum(comb(a+b,s)*abs(s-b) for s in range(a+b+1)),2**(a+b))
                    for a,b in degrees)
    assert conditional(()) == F(1,4)-deviation/(2*len(edges))
    prefix = ()
    while len(prefix) != 6:
        prefix = min((prefix+(v,) for v in range(2)), key=conditional)
    assert exact[prefix] <= conditional(())
    return checks


def inverse(a):
    n = len(a)
    rows = [list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        lead = next(i for i in range(j,n) if rows[i][j])
        rows[j],rows[lead] = rows[lead],rows[j]
        scale = rows[j][j]
        rows[j] = [val/scale for val in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [x-scale*y for x,y in zip(rows[i],rows[j])]
    return [r[n:] for r in rows]


def orbit(n,t,passing):
    words = list(product((1,-1),repeat=n-1))
    powers = [[F(1+sum(x*y for x,y in zip(a,b)),n)**t for b in words] for a in words]
    rowsum = sum(abs(x) for x in powers[0][1:])
    assert max(sum(map(abs,row))-1 for row in powers) == rowsum < F(1,3)
    # Normalized coherent input on the span of all sign powers. The coefficients
    # stay the same in every encoding. Also test a single sign power below.
    checks = 0
    for coeff in [[i%3-1 for i in range(len(words))],[1]+[0]*(len(words)-1)]:
        amplitudes = [sum(x*y for x,y in zip(row,coeff)) for row in powers]
        norm = sum(x*y for x,y in zip(amplitudes,coeff))
        success = F(0)
        for g in range(len(words)):
            indices = [g^w for w in passing]
            principal = [[powers[i][j] for j in indices] for i in indices]
            inv = inverse(principal)
            overlaps = [amplitudes[i] for i in indices]
            prob = sum(x*inv[i][j]*y for i,x in enumerate(overlaps)
                       for j,y in enumerate(overlaps))/norm
            assert 0 <= prob <= 1
            assert prob <= sum(x*x for x in overlaps)/(norm*(1-rowsum))
            success += prob
            checks += 1
        assert success <= len(passing)*(1+rowsum)/(1-rowsum)
    return checks


if __name__ == "__main__":
    print(f"{incidence_mean()} exact conditional native losses")
    settings = count_tests()
    checks = orbit(4, 12, [0,1,4]) + orbit(5, 16, [0,2,3,5])
    print(f"{settings} right words with exact binomial failures and {checks} "
          "rational coherent-state projection probabilities")
