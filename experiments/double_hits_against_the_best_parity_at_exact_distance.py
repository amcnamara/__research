"""Exact integer checks at full distance, before the protected expansion."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb,perm


def spectrum(n,r):
    """Unnormalized binary characters on all r-subsets of n labels."""
    if not 0<=r<=n:
        return [0]*(n+1)
    a,b=0,comb(n,r)
    v=[b]
    for i in range(n):
        c,t=divmod((n-2*r)*b-i*a,n-i)
        assert t==0
        a,b=b,c
        v.append(b)
    assert v==[(-1)**r*x for x in v[::-1]]
    return v


def masks(m,r):
    for p in combinations(range(m),r):
        yield sum(1<<i for i in p)


def blocks(k,a=9,b=2,gap=3):
    # Put g blocks of M labels in the much larger public alphabet d.
    size=1<<((k.bit_length()-1)-gap)
    groups=a*k//(b*size)
    basic,extra=divmod(k,groups)
    counts=[2*(basic+int(j<extra)) for j in range(groups)]
    assert all(x%2==0 and 0<x<size for x in counts) and sum(counts)==2*k
    assert size*groups<=1<<(k*k-1).bit_length()
    return size,counts


def pilots():
    for k in [256,4000,4096,16384,32768,65535]:
        m,counts=blocks(k)
        n=m*len(counts)
        cap=max(Q(-min(spectrum(m,r)),comb(m,r)) for r in set(counts))
        win=1-Q(comb(n-2*k,2),comb(n,2))
        assert win>=Q(56,81)
        rare=1
        for r in set(counts):
            rare*=perm(m,r)**counts.count(r)
        assert rare*2**(2*k)>=m**(2*k)
        # Use a dyadic upper bound for the ordinary excess.
        bits=(cap.denominator.bit_length()-cap.numerator.bit_length())
        assert cap/2<=Q(1,2**bits)
        assert win-Q(1,2)>cap/2
        print('blocks',k,m,len(counts),min(counts),max(counts),
              'ordinary plus <=2^-'+str(bits),'OR',win,flush=True)


def parity(x):
    return x.bit_count()&1


def finite(parts=((4,2),(6,2))):
    n=0
    patterns=[0]
    plain=[]
    for m,r in parts:
        patterns=[s | (t<<n) for s in patterns for t in masks(m,r)]
        n+=m
        p=spectrum(m,r)
        plain.append(Q(-min(p),p[0]))
    costs=[sum(1-2*parity(p&z) for z in patterns) for p in range(1<<n)]
    assert Q(-min(costs),len(patterns))==max(plain)
    R=sum(r for m,r in parts)
    win=comb(n,2)-comb(n-R,2)
    for z in patterns:
        assert sum(bool(z&(1<<a|1<<b)) for a,b in combinations(range(n),2))==win
    # Static and changed-cell product responses on the ordinary
    # two-loop truth table. A public bit may take any value.
    cases=0
    for x in range(4):
        for z in range(4):
            y=x^z
            def f(v):
                return parity(v)^((v>>1)&(z&1))
            assert f(x)^f(y)==int(bool(z))
            for p in range(4):
                for f0 in range(16):
                    for common in range(2):
                        def signal(v):
                            return parity(v&p) ^ ((f0>>((v&1)+2*common))&1)
                        loss=1-2*(signal(x)^signal(y))
                        v,u=1-2*parity(p&z),1-2*(z&1)
                        assert 2*loss>=v+v*u+u-1
                        cases+=1
    print('finite',len(patterns),len(costs),max(plain),Q(win,comb(n,2)),cases)


def hostile():
    # The same marginal support and total need the within-block parity
    # check. One odd block gives a perfect plain mask.
    finite(((4,1),(6,3)))


if __name__=='__main__':
    finite()
    hostile()
    pilots()
