"""Reconstruct both small censuses by incidence, then check the menu and square fees."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import comb

import numpy as np


def census(m):
    # Enumerate actual regions, then count containments in two directions.
    N = 1 << 16
    n = np.array([a.bit_count() for a in range(N)], dtype=np.int64)
    regions = np.zeros(N, dtype=np.int64)
    for g in product(range(4), repeat=4):
        for y in product(range(4), repeat=m):
            R = sum(1 << (4*v + (x ^ g[v])) for x, v in enumerate(y))
            assert R.bit_count() == m
            regions[R] += 1
    den = 256*4**m
    assert regions.sum() == den
    support = np.count_nonzero(regions)
    for i in range(16):
        pair = regions.reshape((-1, 2, 1 << i))
        pair[:, 0] += pair[:, 1]
    assert regions[0] == den
    # jth column counts region choices times j-subsets contained in T.
    moments = np.column_stack([regions * (n == j) for j in range(m+1)])
    for i in range(16):
        pair = moments.reshape((-1, 2, 1 << i, m+1))
        pair[:, 1] += pair[:, 0]
    mass = moments.copy()
    for j in reversed(range(m+1)):
        for k in range(j+1, m+1):
            mass[:, j] -= mass[:, k] * comb(k, j)
    assert mass.min() == 0 and np.all(mass.sum(axis=1) == den)
    assert np.all(16 * (mass @ np.arange(m+1)) == m*n*den)
    ref = np.column_stack([comb(m, i)*n**i*(16-n)**(m-i) for i in range(m+1)])
    delta = abs(mass*16**m-ref*den).sum(axis=1)
    forced = mass[:, 1:] @ np.array([2**j for j in reversed(range(m))])
    scores = [F(int(a.max()), d) for a, d in (
        (mass[:, 1], den), (forced, den*2**(m-1)), (delta, 2*den*16**m))]
    print("incidence", m, support, "regions, peak singleton / force / TV", *scores)
    expected = {3: [F(1027,2048), F(657,1024), F(33,512)],
                4: [F(1037,2048), F(20713,32768), F(31,256)]}
    assert scores == expected[m]


def shifts():
    # Disable whole dyadic blocks, including the spare zero, after one XOR.
    trials = 0
    for r in range(1, 10):
        X = 1 << r
        for m in range(X//2, X):
            base = [x for x in range(1, X) if m >> (x.bit_length()-1) & 1]
            assert len(base) == m
            for k in range(r+1):
                H = 1 << k
                # The translates run through exactly one coset per starting point.
                hit = [0]*(X//H)
                for x in base:
                    hit[x % len(hit)] += 1
                assert all(abs(n*X - m*H) <= X for n in hit)
                if H == X:
                    assert hit == [m]
                trials += 1
    print("dyadic menus", trials)


def law(a):
    v = [1]
    for p in a:
        v = [(1-p)*x+p*y for x, y in zip(v + [0], [0] + v, strict=True)]
    return v


def price():
    # Exact whole histogram distances for all multisets on a four-step grid.
    trials = moves = 0
    peak = F(0)
    for m in range(1, 9):
        for row in combinations_with_replacement([F(i, 4) for i in range(5)], m):
            a = list(row)
            p = sum(a) / m
            budget = sum((x-p)**2 for x in a)
            actual = law(a)
            spent = F(0)
            while min(a) < p:
                i, j = a.index(max(a)), a.index(min(a))
                cost = 2*(a[i]-p)*(p-a[j])
                a[i], a[j] = p, a[i]+a[j]-p
                assert all(0 <= x <= 1 for x in a)
                spent += cost
                moves += 1
            tv = sum(abs(u-v) for u, v in zip(actual, law(a), strict=True))/2
            assert tv <= spent == budget
            if budget:
                peak = max(peak, tv/budget)
            trials += 1
    print("balanced laws", trials, "moves", moves, "peak ratio", peak)
    assert peak == 1


def planes():
    # Even parity is perfectly uniform on seven out of eight positions.
    # Add one further zero word, making every short nonempty bias exactly 1/129.
    words = [x for x in range(256) if x.bit_count()%2 == 0] + [0]
    for s in range(1, 255):
        assert sum((-1)**((w&s).bit_count()) for w in words) == 1
    worst = [F(0)] * 3
    trials = 0
    for n in range(9):
        for y in range(1 << n):
            hits = [((w^y) & ((1 << n)-1)).bit_count() for w in words]
            mass = [F(hits.count(i), len(words)) for i in range(n+1)]
            ref = [F(comb(n, i), 2**n) for i in range(n+1)]
            delta = [a-b for a,b in zip(mass, ref)]
            fees = [abs(sum(delta[i] * 2**(n-i) for i in range(1, n+1)))/2**n * 2,
                    abs(sum(delta[i] * 2**(n-i) for i in range(n+1)))/2**n,
                    sum(abs(v) for v in delta[:2])+abs(sum(delta[:2]))]
            if n <= 7:
                assert fees[0] <= F(4, 129) and fees[1] <= F(1, 129)
                assert fees[2] <= F(2*(1+n), 129)
            worst = [max(u,v) for u,v in zip(worst,fees)]
            trials += 1
    print("signed literal sets", trials, "worst force, transform, twice capped TV", *worst)


if __name__ == "__main__":
    census(3)
    census(4)
    shifts()
    price()
    planes()
