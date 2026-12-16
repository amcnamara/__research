"""Exact signed two-position certificates at the sparse spectral minimum.

The sign of the one changing array cell is coupled to one common bit.
Orbit reduction concerns only the names of at most six latent vertices.
All PSD checks are exact, with a shared trace-zero diagonal across weights.
"""
from collections import Counter
from itertools import permutations,combinations_with_replacement as triu
from math import gcd


def profiles():
    def normalized(A,Bs):
        n=1+max(A+sum(Bs,()))
        def key(p,T):
            return tuple(sorted(p[i] for i in T))
        return min((key(p,A),tuple(sorted(key(p,B) for B in Bs)))
                   for p in permutations(range(n)))
    for A in ((0,0),(0,1)):
        for B in triu(range(4),2):
            if normalized(A,(B,))!=(A,(B,)):
                continue
            # The complementary unary table changes only the ordinary
            # parity mask on the observed array cell. Enumerate bit 0 off.
            if B[0]==B[1]:
                for t in range(0,16,2):
                    yield A,B,None,t
            else:
                for mode in ('first','last','delta'):
                    yield A,B,None,mode
        for B,C in triu(triu(range(6),2),2):
            if B==C or normalized(A,(B,C))!=(A,(B,C)):
                continue
            for mode in ('xor','both','different','equal'):
                yield A,B,C,mode


def vertex_count(A,B,C,mode):
    used=set(A+B+(C or ()))
    assert used==set(range(len(used)))
    return len(used)


def monomial(T,x):
    return x>>T[0] & x>>T[1] & 1


def edge(profile,x,y):
    A,B,C,mode=profile
    if monomial(A,x)==monomial(A,y):
        return 1
    b=monomial(B,x)
    e=monomial(B,y)
    if isinstance(mode,int):
        flag=(mode>>(b+2*e))&1
    elif C is None:
        flag={'first':b,'last':e,'delta':b^e}[mode]
    else:
        c=monomial(C,x)
        d=monomial(C,y)
        both=(b^e)&(c^d)
        flag={'xor':b^c,'both':both,'different':both&(b^c),
              'equal':both&(1^b^c)}[mode]
    return 1-2*flag


def matrix(P,t):
    n=vertex_count(*P)
    def item(i,j):
        h=(i^j).bit_count()
        if h==0:
            return n+t*t+3
        if h>2:
            return 0
        return (edge(P,i,j)+edge(P,j,i))*(t if h==1 else 1)
    return [[item(i,j) for j in range(1<<n)] for i in range(1<<n)]


def psd(H):
    # A negative leading pivot fails. A zero pivot must have a zero
    # row. Otherwise take its positively scaled Schur complement.
    while H:
        a=H[0]
        if a[0]<0:
            return False
        if not a[0]:
            if any(a):
                return False
            H=[r[1:] for r in H[1:]]
            continue
        V=[[a[0]*r[i]-r[0]*a[i] for i in range(1,len(r))] for r in H[1:]]
        h=gcd(*(gcd(*r) for r in V)) or 1
        H=[[x//h for x in r] for r in V]
    return True


def allowances(P):
    n=vertex_count(*P)
    yield 'zero',[0]*(1<<n)
    sums=[sum(row) for row in matrix(P,1-n)]
    yield 'rows',[sum(sums)-len(sums)*x for x in sums]
    if n==3:
        yield 'overlap',[8*i for i in [-4,-1,-4,2,-4,2,-3,12]]


def check():
    counts,by_degree=Counter(),Counter()
    raw_fail=checks=lo=hi=0
    for P in profiles():
        q=vertex_count(*P)
        rows=[matrix(P,t) for t in range(1-q,q+2,2)]
        raw_fail+=sum(not psd(H) for H in rows)
        for key,z in allowances(P):
            assert sum(z)==0
            if all(psd([[len(z)*a+(z[i] if i==j else 0) for j,a in enumerate(row)]
                        for i,row in enumerate(H)]) for H in rows):
                if key=='overlap':
                    print('overlap',P)
                lo=min(lo,min(z)//len(z))
                hi=max(hi,max(z)//len(z))
                counts[key]+=1
                break
        else:
            raise AssertionError(P)
        checks+=len(rows)
        by_degree[q]+=1
    print('profiles',sum(by_degree.values()),sorted(by_degree.items()))
    print('checks',checks,'failed before compensation',raw_fail,counts,lo,hi)
    assert counts=={'zero':158,'rows':22,'overlap':3}
    assert raw_fail==74 and checks==765


if __name__=='__main__':
    check()
