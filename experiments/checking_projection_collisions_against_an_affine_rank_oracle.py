"""Check the collision bound and compare to the rank of a stacked linear map."""

from itertools import combinations
from math import comb
from random import Random

from listing_public_filter_masks_by_projecting_the_affine_identities import (
    acquire, masks, read)
from separating_a_public_filter_by_cubic_pfaffian_consequences import (
    five, printed, units)
from testing_affine_identities_when_the_mixed_polar_has_rank_two import linear_chart


def dimension(columns):
    rows = {}
    for x in columns:
        while x:
            b = x&-x
            if b not in rows:
                rows[b] = x
                break
            x ^= rows[b]
    return len(rows)


def brute(n,rows):
    """Use rank(M,B)-rank(M) for rank of B restricted to ker M."""
    terms = {sum(part):0 for d in range(4) for part in combinations(units(n),d)}
    pos = {x:i for i,x in enumerate(terms)}
    m = len(rows)
    M = []
    for a in [0]+units(n):
        for f in rows:
            v = 0
            for z in f:
                v ^= 1<<pos[z|a]
            M.append(v)
    low = dimension(M[:m])
    high = dimension(M)
    result = {}
    for b in range(1,1<<m):
        MB = [v|(((b>>(i%m))&1)<<(len(pos)+i//m)) for i,v in enumerate(M)]
        if dimension(MB[:m])==low:
            result[b] = dimension(MB)-high
    return result


def field_collision():
    F = [{3},{12},{48},{192},{384},{320}]
    expected = [b for b,r in brute(9,F).items() if r<=2]
    C,log = masks(9,F,shortcut=False)
    assert C==expected==[1,2,4]
    assert len(log)==3
    assert all(name=="field" and r==8 and sum(d.values())==10795 for name,r,d in log)
    assert [d.get(6,0) for _,_,d in log]==[127,127,0]
    print("field masks, projections",C,log)


def small():
    rng = Random(14)
    checked = 0
    for seed in range(48):
        n = 6
        terms = [i|j for i,j in combinations(units(n),2)]
        rows = [{x} for x in rng.sample(terms,4)]
        rows.append({rng.choice(terms),rng.choice(units(n)),0})
        rows = linear_chart(n,rows,seed)
        for _ in range(25):
            i,j = rng.sample(range(5),2)
            rows[i] ^= rows[j]
        rows += [rows[0]^rows[1],set()]
        exact = brute(n,rows)
        for t in (0,1,2):
            expected = [b for b,r in exact.items() if r<=t]
            C,_ = masks(n,rows,t)
            assert C==expected
            checked += 1
    print("rank comparisons",checked)
    # The zero mask is omitted. A nonzero mask can still have rank zero.
    rows = printed(5,five(True),0)
    n,F,_,_,_ = acquire(rows)
    assert brute(n,F)[31]==0
    assert read(rows,0)[:2]==(None,[31])
    print("zero rank, negative clauses",len(rows))


def growth():
    for m in range(1,9):
        F = [{3<<(2*i)} for i in range(m)]
        ranks = brute(2*m,F)
        assert len(ranks)==(1<<m)-1
        assert all(v==2*k.bit_count() for k,v in ranks.items())
        for t in (2,4):
            expected = sum(comb(m,i) for i in range(1,t//2+1))
            assert sum(d<=t for d in ranks.values())==expected
    print("disjoint products up to 8, every nonempty mask")


if __name__=="__main__":
    field_collision()
    small()
    growth()
