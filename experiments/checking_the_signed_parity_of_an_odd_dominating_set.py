"""Check each random-mask coefficient and exact performance on signed rows.

Do not enumerate the source solutions to choose the random mask.
"""
from collections import Counter
from random import Random

from choosing_a_single_parity_from_masked_trigger_products import (
    basis, inspect, ok, parity, relabel, rename, signs,
    shorten, source, support, trial,
)


def exact(k,active,edges,rng):
    R,D,S,A,n,L,c=trial(k,active,edges,rng)
    m=len(R.pins)
    r=len(R.pivots)
    wins=0
    valid=0
    choices=0
    for u in range(1<<m):
        z=R.transpose(u&S)
        checks=S&~z
        rankbit=sum(((z>>j)&1)<<i for i,j in enumerate(R.pivots))
        assert bool(rankbit)==bool(z)
        valid+=not checks
        base=R.mask(u,0,1,0)
        toggle=0
        for i in range(m):
            observed=parity(D&(R.mask(u,1<<i,1,0)^base))
            assert observed==(checks>>i)&1
            toggle|=observed<<i
        for t in range(1,1<<r):
            s=rng.randrange(1<<m)
            fair=rng.getrandbits(n)
            raw=R.mask(u,s,t,fair)
            hit=parity(D&raw)
            assert hit==parity(checks&s)^parity(rankbit&t)
            if toggle:
                reverse=R.mask(u,s^(toggle&-toggle),t,fair)
                assert hit^parity(D&reverse)
                wins+=1
            else:
                wins+=2*hit
            choices+=2
        a=rng.getrandbits(n)
        assert R.mask(u,0,0,a)==a
        wins+=1
        choices+=2
    assert valid==1<<(m-A)
    assert choices==1<<(m+r+1)
    assert 2*wins-choices==1<<(m-A+1)
    return r,A,choices


def exhaustive():
    rng=Random(6328)
    counts=Counter()
    for edges in (False,True):
        for active in range(1,16):
            r,A,choices=exact(3,active,edges,rng)
            counts[r,A,choices]+=1
    print("all small supports",sorted(counts.items()),flush=True)
    counts=Counter()
    for active in range(1,256):
        r,A,choices=exact(4,active,True,rng)
        counts[r,A,choices]+=1
    print("eight signed tags",sorted(counts.items()),flush=True)


def outside(k,rng):
    n,F,(x,y),pins,products=source(k,0)
    assert x==y
    # One free physical name. The reset no longer merges.
    cols,rows=rename(n+1,F,rng)
    A,B=relabel(x,cols),relabel(y|1<<n,cols)
    assert ok(rows,A) and ok(rows,B)
    R=inspect(set.union(*shorten(rows)))
    assert not (A^B)&R.cleared
    for t in range(1<<len(R.pivots)):
        u,s=rng.getrandbits(len(pins)),rng.getrandbits(len(pins))
        a=rng.getrandbits(n+1)
        pair=R.mask(u,s,t,a)^R.mask(u,s,t,a^A^B)
        assert pair==A^B
    print("no merger",k,len(R.pins),A!=B,flush=True)


def wide():
    rng=Random(90310)
    for k in (5,6,7):
        m=len(signs(k))
        for mask in (1,(1<<m)-1,rng.getrandbits(m)):
            R,D,S,A,n,L,c=trial(k,mask,True,rng)
            assert len(R.pivots)==k
            if mask==1:
                assert A==1
            elif mask==(1<<m)-1:
                assert A==k
            for _ in range(100):
                u,s,t=rng.getrandbits(m),rng.getrandbits(m),rng.randrange(1,1<<k)
                a=R.mask(u,s,t,rng.getrandbits(n))
                z=R.transpose(u&S)
                v=sum(1<<R.pivots[j] for j in support(t))
                assert parity(D&a)==parity((S&~z)&s)^parity(z&v)
            print("large",k,n,L,m,S.bit_count(),A,"gain exponent",k+A+1,flush=True)
        outside(k,rng)


if __name__=="__main__":
    exhaustive()
    wide()
