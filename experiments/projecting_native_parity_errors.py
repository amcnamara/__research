"""Exact checks of one-error quartets, native syndrome projection and quadratic counts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def xor_columns(columns, bits):
    value = 0
    while bits:
        bit = bits & -bits
        value ^= columns[bit.bit_length()-1]
        bits ^= bit
    return value


def affine(columns, target):
    """Particular vector and a null basis for the column system, or None."""
    pivots = {}
    null = []
    for i,col in enumerate(columns):
        tag = 1 << i
        while col and col.bit_length() in pivots:
            v,w = pivots[col.bit_length()]
            col ^= v
            tag ^= w
        if col:
            pivots[col.bit_length()] = col,tag
        else:
            null.append(tag)
    chosen = 0
    while target:
        if target.bit_length() not in pivots:
            return None
        col,tag = pivots[target.bit_length()]
        chosen ^= tag
        target ^= col
    return chosen,null


def reducer(columns):
    pivots = {}
    for col in columns:
        while col and col.bit_length() in pivots:
            col ^= pivots[col.bit_length()]
        if col:
            pivots[col.bit_length()] = col
    basis = [pivots[k] for k in sorted(pivots,reverse=True)]
    def reduce(x):
        coeff = 0
        for j,v in enumerate(basis):
            if x & (1 << (v.bit_length()-1)):
                x ^= v
                coeff |= 1 << j
        return x,coeff
    return len(basis),reduce


def gauss(n, f):
    zero = f(0)
    monomials = {0} if zero else set()
    singles = [f(1 << i)^zero for i in range(n)]
    for i in range(n):
        if singles[i]:
            monomials.add(1 << i)
    for i,j in combinations(range(n),2):
        pair = (1 << i) | (1 << j)
        if f(pair)^singles[i]^singles[j]^zero:
            monomials.add(pair)
    factor = 1
    while True:
        pair = next((s for s in monomials if s.bit_count() == 2),0)
        if not pair:
            if any(monomials):
                return 0
            return factor*(1 << n)*(-1 if 0 in monomials else 1)
        a = pair & -pair
        b = pair ^ a
        left = [s ^ a for s in monomials if s & a and s != pair]
        right = [s ^ b for s in monomials if s & b and s != pair]
        monomials = {s for s in monomials if not s & pair}
        for u,v in product(left,right):
            monomials.symmetric_difference_update({u | v})
        factor *= 2
        n -= 2


def counts(groups, target):
    ds = [a^b^c^d for a,b,c,d in groups]
    k,reduce = reducer(ds)
    base = xor_columns([g[0] for g in groups],(1 << len(groups))-1)
    lin = [v for a,b,c,_ in groups for v in (a^b,a^c)]
    sol = affine([reduce(v)[0] for v in lin],reduce(base^target)[0])
    if sol is None:
        return None
    start,free = sol
    def discrepancy(seed):
        choice = start ^ xor_columns(free,seed)
        total = target
        for i,g in enumerate(groups):
            total ^= g[(choice >> (2*i)) & 3]
        return total

    first = discrepancy(0)
    repair,_ = affine(ds,first)
    assert repair.bit_count() <= k
    assert first == xor_columns(ds,repair)
    def projected(seed):
        rem,coeff = reduce(discrepancy(seed))
        assert rem == 0
        return coeff
    ds_coords = [reduce(d)[1] for d in ds]
    hist = [0]*(len(groups)+1)
    for lam in range(1 << k):
        signsum = gauss(len(free),lambda z: (lam & projected(z)).bit_count() % 2)
        coefficients = [signsum]
        for d in ds_coords:
            sign = (-1)**((d & lam).bit_count() % 2)
            coefficients = [x+y for x,y in zip(coefficients+[0],[0]+[sign*c for c in coefficients])]
        hist = [x+y for x,y in zip(hist,coefficients)]
    assert all(x % (1 << k) == 0 for x in hist)
    return [x >> k for x in hist],k


def compare_counts(groups,target):
    result = counts(groups,target)
    brute = Counter()
    for choices in product(range(4),repeat=len(groups)):
        value = target
        for g,i in zip(groups,choices):
            value ^= g[i]
        ds = [a^b^c^d for a,b,c,d in groups]
        for toggle in range(1 << len(groups)):
            if xor_columns(ds,toggle) == value:
                brute[toggle.bit_count()] += 1
    if result is None:
        assert not brute
    else:
        hist,k = result
        assert list(hist) == [brute[a] for a in range(len(groups)+1)]
        assert any(hist[:k+1])
    return result


def raw_gadget():
    # Sites in order (a,u,v,b,w,z); patterns are in the displayed clause order.
    rows = ((0,1,2),(0,3,4),(1,3,5),(2,4,5))
    forbidden = ((0,1,1),(0,0,1),(0,0,1),(0,0,1))
    preferred = (1,0,0,0)
    assert all(1-(sum(f)%2) == t for f,t in zip(forbidden,preferred))
    checks = 0
    for a,b in product(range(2),repeat=2):
        fibers = {}
        for u,v,w,z in product(range(2),repeat=4):
            word = (a,u,v,b,w,z)
            raw = [tuple(word[i] for i in row) for row in rows]
            err = sum(((sum(out) % 2)^t) << j for j,(out,t) in enumerate(zip(raw,preferred)))
            loss = sum(actual == f for actual,f in zip(raw,forbidden))
            fibers.setdefault(err,[]).append(loss)
            checks += 1
        assert set(fibers) == {e for e in range(16) if e.bit_count() % 2}
        assert all(len(values) == 2 for values in fibers.values())
        assert all(min(fibers[e]) == 0 for e in (1,4,8))
    incidence = [sum(1 << v for v in row) for row in rows]
    # An additional distinct-scope circuit shares just the first row of the quartet.
    coupled = incidence + [(1 << i)|(1 << j)|(1 << k)
                           for i,j,k in ((0,6,7),(1,6,8),(2,7,8))]
    for matrix,k_expected in ((incidence,0),(coupled,1)):
        _,dependencies = affine(matrix,0)
        hs = [sum(((dep >> i)&1) << j for j,dep in enumerate(dependencies))
              for i in range(len(matrix))]
        answer = compare_counts([hs[:4]],hs[0])
        assert answer is not None and answer[1] == k_expected and answer[0][0] > 0
    return checks


def shells():
    count = 0
    largest = 0
    for r in (1,2,4,8,16,32):
        free = 7
        m = 4*r+free
        ways = [comb(free,i) for i in range(free+1)]
        for _ in range(r):
            new = [0]*(len(ways)+4)
            for i,v in enumerate(ways):
                new[i+1] += 4*v
                new[i+3] += 4*v
            ways = new
        ratios = [Fraction(n,comb(m,t)) for t,n in enumerate(ways)]
        assert max(ratios) <= Fraction(m+1,1 << r)
        if r == 32:
            largest = max(ratios)
        count += len(ways)
    return count,largest


if __name__ == '__main__':
    raw = raw_gadget()
    rng = Random(713)
    systems = 0
    for r in range(1,5):
        for _ in range(24):
            groups = [tuple(rng.randrange(16) for _ in range(4)) for _ in range(r)]
            compare_counts(groups,rng.randrange(16))
            systems += 1
    # Extensive quotient rank and a single quadratic discrepancy direction.
    groups = [(0,1 << i,1 << (18+i),(1 << i)^(1 << (18+i))^1)
              for i in range(1,19)]
    hist,k = counts(groups,0)
    assert k == 1 and hist == [comb(18,t) if t%2 == 0 else 0 for t in range(19)]
    tested,worst = shells()
    print('Raw pinned words, random syndrome systems, checked weight shells:',raw,systems,tested)
    print('Largest passing weight-shell fraction with 32 odd quartets:',worst)
