"""Coordinate compression of oblique Boolean restrictions and sharp scalar aperture."""

from itertools import combinations
from random import Random
from quadratic_pair_dichotomy import bits, parity
from balanced_three_readouts import xor


def evaluate(anf, x):
    return xor(value for term,value in anf.items() if x & term == term)


def jet(anf, rows, selected, r):
    """All nonlinear coefficients over input u for the masked affine substitution.

    Each bit-packed row describes its linear coefficients, with its offset at r.
    """
    evaluations = [evaluate(anf, selected & sum(parity(row & (u | (1 << r))) << i
                                                for i,row in enumerate(rows)))
                   for u in range(1 << r)]
    for j in range(r):
        for u in range(1 << r):
            if u >> j & 1:
                evaluations[u] ^= evaluations[u ^ (1 << j)]
    return tuple(evaluations[u] for u in range(1 << r) if u.bit_count() >= 2)


def shrink(start, degree, accepts):
    assert accepts(start)
    selected = start
    while selected.bit_count() > degree:
        sites = list(bits(selected))
        chunks = [sum(1 << i for i in sites[j::degree+1]) for j in range(degree+1)]
        # A nonzero evaluation on all blocks implies another nonzero one.
        for removed in range(1, 1 << len(chunks)):
            word = selected ^ xor(chunks[j] for j in bits(removed))
            if accepts(word):
                selected = word
                break
        else:
            raise AssertionError('nonzero Boolean derivative above the degree bound')
    return selected


def scalar_checks():
    total = good = 0
    n = 3
    for table in range(1 << (1 << n)):
        y = [table >> i & 1 for i in range(1 << n)]
        robust = all(len({v^parity(i & l) for i,v in enumerate(y)}) == 2
                     for l in range(1 << n))
        parallelogram = any(y[x]^y[x^a]^y[x^b]^y[x^a^b]
                            for x in range(1 << n) for a,b in combinations(range(1,1 << n),2))
        assert robust == parallelogram
        good += robust
        total += 1
    return total,good


def main():
    from math import comb
    rng=Random(52273)
    cases = reductions = lost = 0
    for h,r,d in ((1,2,2),(1,2,4),(2,2,3),(1,3,2),(1,3,3)):
        bound=d*h*sum(comb(r,j) for j in range(2,min(r,d)+1))
        for _ in range(13):
            n=2*bound+7
            anf={}
            for _ in range(3*n):
                supp=rng.sample(range(n), rng.randrange(d+1))
                anf[sum(1 << i for i in supp)]=rng.randrange(1 << h)
            rows=[rng.randrange(1 << (r+1)) for _ in range(n)]
            target=jet(anf,rows,(1 << n)-1,r)
            sparse=shrink((1 << n)-1,bound,lambda s:jet(anf,rows,s,r)==target)
            assert sparse.bit_count()<=bound
            cases += 1
            reductions += n-sparse.bit_count()
            lost += int(sparse.bit_count()<r)
    assert shrink(255,8,lambda m:m==255)==255
    print(cases,'oblique substitutions with all nonlinear coefficients retained,',reductions,
          'discarded coordinates,',lost,'sparse supports below section dimension;')
    print('scalar three-input tables and robust cases:',scalar_checks())


if __name__=='__main__':
    main()
