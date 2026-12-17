"""Aligned signed root measurements with anonymous reports.

--literal emits the small genuine signed pair at every reprint in both controls.
The statistical test itself always uses the same hidden root in a whole trial.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import partial
from itertools import combinations, product
from math import comb, prod
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    H, X, chord, circuit, high, make_source, parity, rename, relabel, satisfied,
)


def sign(x):
    return 1 - 2 * parity(x)


def reports(u, ds, n):
    return tuple(sorted(sum(((d ^ u) >> i & 1) << j
                            for j, d in enumerate(ds)) for i in range(n)))


def bins(ds, n):
    groups = {}
    for i in range(n):
        w = tuple((d ^ ds[0]) >> i & 1 for d in ds[1:])
        groups[w] = groups.get(w, 0) | 1 << i
    return tuple(groups.values())


def alternating(m, a, j):
    return sum((-1)**t * comb(a, t) * comb(m-a, j-t)
               for t in range(max(j-m+a, 0), min(a, j)+1))


def expected(x, u, ds, n):
    def value(group):
        m, a = group.bit_count(), (x & group).bit_count()
        j = ((ds[0] ^ u) & group).bit_count()
        return F(alternating(m, a, j), comb(m, j))
    return sign(ds[0] & x) * prod(value(g) for g in bins(ds, n))


def moments(x, n, ds):
    counts = Counter()
    totals = Counter()
    for u in range(1 << n):
        label = reports(u, ds, n)
        counts[label] += 1
        totals[label] += sign(u & x)
    for u in range(1 << n):
        label = reports(u, ds, n)
        assert expected(x, u, ds, n) == F(totals[label], counts[label])
    size = prod(comb(g.bit_count(), (g & x).bit_count()) for g in bins(ds, n))
    ell1 = F(sum(map(abs, totals.values())), 1 << n)
    ell2 = sum(F(t*t, counts[l]) for l,t in totals.items()) / (1 << n)
    assert ell2 == F(1,size) and ell1**2 <= ell2 <= ell1
    return ell1, ell2


def all_splits():
    # Condition on ordered d_1. Remove it by translating the uniform u.
    for n, r in ((4, 1), (4, 2), (4, 3), (6, 2)):
        total = Counter()
        for ds in product(range(1 << n), repeat=r-1):
            for w in range(1, n//2+1):
                a,b = moments((1 << w)-1, n, (0, *ds))
                total[w,1] += a
                total[w,2] += b
        count = 1 << (n*(r-1))
        print('fresh', n, r, [(w,total[w,1]/count,total[w,2]/count)
                              for w in range(1, n//2+1)])
    # With just four coordinates, q=6 fresh reprints, iid bins among 32.
    # Partition on equality classes instead of running 2^20 placements.
    def partitions(m):
        if m == 1:
            yield (0,)
            return
        for earlier in partitions(m-1):
            for j in range(2+max(earlier)):
                yield (*earlier,j)
    a = b = mass = F()
    for pattern in partitions(4):
        prob = F(prod(32-j for j in range(1+max(pattern))), 32**4)
        ds = (0, *(sum((d >> j & 1) << i for i,d in enumerate(pattern))
                    for j in range(5)))
        l1,l2 = moments(9,4,ds)
        a += prob*l1
        b += prob*l2
        mass += prob
    assert mass == 1 and b <= a < 1
    print('fresh', 4, 6, a, b)


def coupled(a, b, c, d):
    return (a, b, c, d, a ^ b ^ c ^ 10, a ^ b ^ d ^ 12)


def recover(labels, first):
    seen = u = 0
    for v in labels:
        i = parity(v & 0b010111) | (parity(v & 0b101011) << 1)
        assert not (seen >> i & 1)
        seen |= 1 << i
        u |= (v & 1) << i
    assert seen == 15
    return u ^ first


def triples():
    for site in range(4):
        law = [tuple(d >> site & 1 for d in coupled(*(x << site for x in bits)))
               for bits in product(range(2),repeat=4)]
        for ix in combinations(range(6),3):
            assert set(Counter(tuple(v[i] for i in ix) for v in law).values()) == {2}
    for base in product(range(16), repeat=4):
        ds = coupled(*base)
        # Every u is equivalent to translating all four inputs.
        assert recover(reports(0, ds, 4), ds[0]) == 0
    print('coupled all triples and', 16**4, 'ordered choices')


def shared_dummy():
    # X = (x, complement x), here x=1, X=9.
    for u in range(16):
        m = sum(sign(u & (x | ((3-x) << 2))) for x in range(4))
        assert m == (4 * sign(u >> 2) if (u & 3) == u >> 2 else 0)
    ds = coupled(1, 5, 3, 14)
    assert moments(9, 4, ds) == (1,1)
    print('coupled synthetic residual absolute mean', F(1,4))


CHANGES = [chord(high(H,x)) for x in X]


def score(change, orientation):
    # Draw a public address guess and then adjust the random parity mask.
    total = 0
    for j, other in enumerate(CHANGES):
        for r in range(256):
            m = r ^ ((other & -other) if parity(r & other) ^ (j & 1) ^ orientation else 0)
            total += sign(m & change)
    return F(total, 2048)


def real_source(u, d):
    # Reuse the unchanged four trailing shares as the public d.
    for seed in range(2048):
        rng = Random(seed)
        a,b,c,e,f = [rng.randrange(32) for _ in range(5)]
        if b ^ c ^ e ^ f == d << 1:
            return partial(make_source, 9, seed, first_row_delta=a ^ ((d ^ u) << 1))
    raise AssertionError(d)


def signed(u, d, expected_mask, literal):
    rows = real_source(u,d)
    old, word, z, _ = rows()
    assert z & 1 == parity(expected_mask & 9) and u == expected_mask
    assert satisfied(old, word, word)
    change = CHANGES[z & 7]
    sizes = (len(old),)
    if literal:
        f, actual = circuit(400, source=rows)
        assert actual == word
        n, numbered = f.full()
        col, formula = rename(n, numbered, Random(847))
        a,b = (relabel(w, col) for w in f.pair(actual))
        assert a != b and satisfied(formula, a, b)
        physical = sum(((a ^ b) >> (abs(col[f.tags[i,i]])-1) & 1) << i for i in range(8))
        assert physical == change
        sizes = (n, len(formula))
    assert score(change, parity(expected_mask & 9)) == F(1,8)
    print('u, d, z, diagonal, sizes', u, d, z, change, sizes, flush=True)


def run(literal):
    assert len(set(CHANGES)) == 8 and min(CHANGES) > 0
    for j, c in enumerate(CHANGES):
        for bit in range(2):
            assert score(c,bit) == F(1-2*((j ^ bit) & 1),8)
    all_splits()
    triples()
    shared_dummy()
    ds = coupled(1, 5, 3, 14)
    assert len(set(ds)) == 6
    for u in (3,6):
        labels = reports(u,ds,4)
        for d in ds:
            signed(u,d,recover(labels,ds[0]),literal)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    run(parser.parse_args().literal)
