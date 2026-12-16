"""Hostile finite checks for the sharper profile comparison.

All site-sign averages below include the probability of drawing
distinct sites. Independent low labels and an ordered kernel are
assumed. We test the cost of changing each convention separately.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, prod, perm

from reading_a_free_suffix_after_the_hidden_odd_powers import X, parity


@lru_cache(None)
def signed(n,b,j):
    """Ordered choices without repetitions and with b negative sites."""
    if not 0<=b<=n or j>n:
        return 0
    return factorial(j)*sum((-1)**i*comb(b,i)*comb(n-b,j-i) for i in range(j+1))


def difference(L,b,t,j,bad=False):
    return sum(
        comb(j,p)*(-2)**p*(t**p if bad else perm(t,p))*signed(L-p,b,j-p)
        for p in range(min(t,j)+1)
    )


def univariate():
    total = fail = brute = 0
    for L in range(1,21):
        for j in range(L+4):
            for b in range(L+1):
                for t in range(L-b+1):
                    a = signed(L,b+t,j)
                    assert difference(L,b,t,j)==a
                    fail += difference(L,b,t,j,True)!=a
                    total += 1
                    if L<=6:
                        assert a==sum(prod(-1 if s<b+t else 1 for s in y)
                                      for y in permutations(range(L),j))
                        brute += 1
    print("univariate",total,"ordered",brute,"wrong powers",fail)
    assert fail


def visible(groups,low,w,L,leak=False):
    # Group zero contains the observed site (0,0). The ordered step
    # matters. Only this group retains an exact count.
    hits = list(zip(groups,low))
    if len(set(hits))<len(low):
        return 0
    hit = hits.index((0,0))+1 if (0,0) in hits else 0
    mask = (-1)**sum((0<y<=w[0] if h==0 else y<w[h]) for h,y in hits)
    return mask*(-1)**(hit*(groups[0]+1)+(leak and hit and low[-1]==0))


def ordered():
    # Factor against a direct count even when queried steps share labels.
    M,L,r = 3,4,4
    queries = adverse = 0
    for I in product(range(M),repeat=r):
        j = Counter(I)
        for w in product(range(2),range(3),range(3)):
            first = 0
            for low in product(range(L),repeat=j[0]):
                if len(set(low))<len(low):
                    continue
                pos = [h for h in range(r) if I[h]==0]
                hit = pos[low.index(0)]+1 if 0 in low else 0
                first += (-1)**(sum(0<x<=w[0] for x in low)+hit*(I[0]+1))
            ans = first*prod(difference(L,w[h]//2*2,w[h]%2,j[h]) for h in (1,2))
            a = b = 0
            for low in product(range(L),repeat=r):
                a += visible(I,low,w,L)
                b += visible(I,low,w,L,True)
            queries += 1
            assert ans==a
            adverse += ans!=b
    assert adverse>0
    print("ordered kernels",queries,"leaked last position",adverse)


def occupancies(M,r):
    if M==1:
        yield (r,)
        return
    for i in range(r+1):
        for rest in occupancies(M-1,r-i):
            yield (i,)+rest


def profile(L,b,p,j):
    return prod(comb(z,v)*signed(L-v,y,z-v) for y,v,z in zip(b,p,j)) if all(
        z>=v for v,z in zip(p,j)) else 0


def grid():
    M,L,r = 6,64,7
    coarse = (8,0,24,8,16,16)
    fine = (1,1,1,0,0,1)
    tests = [(j,factorial(r)//prod(factorial(x) for x in j)) for j in occupancies(M,r)]
    seen = energies = 0
    for p in product(*(range(t+1) for t in fine)):
        u = sum(p)
        moment = envelope = 0
        for j,n in tests:
            f = profile(L,coarse,p,j)
            g = prod(1<<(z) if v>0 else L-2*b if z==1 else 1
                     for b,v,z in zip(coarse,p,j))
            a = sum(v==0 and z==1 for v,z in zip(p,j))
            assert abs(f)*L**a<=g*L**(r-u)
            assert abs(f)<=comb(r,u)*L**(r-u)
            moment += n*f*f*L**(2*u)
            envelope += n*g*g*L**(2*(r-a))
        assert moment<=envelope
        energies += moment>0
    for j,n in tests:
        terms = Counter()
        for p in product(*(range(t+1) for t in fine)):
            u = sum(p)
            terms[u] += prod((-2)**v*perm(t,v) for v,t in zip(p,fine))*profile(L,coarse,p,j)
        exact = prod(signed(L,b+t,z) for b,t,z in zip(coarse,fine,j))
        assert sum(terms.values())==exact
        for u,x in terms.items():
            assert abs(x)<=comb(r,u)*2**u*L**(r-u)
        seen += n
    assert seen==M**r
    print("grid",len(tests),seen,"nonzero energies",energies)


def balanced():
    # Fix a half mask corresponding to one high-label bit. XOR of
    # all its hit signs reads an arbitrary affine form of the six
    # odd-power coordinates, with constant.
    empirical = [sum((-1)**parity(a&((v<<1)|1)) for v in X) for a in range(128)]
    ideal = [8-2*a.bit_count() for a in range(256)]
    def moment(signs,r):
        return Q(sum((4-u)**r for u in signs),len(signs))
    pairs = [(moment(empirical,r),moment(ideal,r)) for r in range(1,9)]
    assert all(a==b for a,b in pairs[:-1]) and pairs[-1][0]!=pairs[-1][1]
    print("paired empirical moments through seven, eighth",*pairs[-1])


if __name__=="__main__":
    univariate()
    ordered()
    grid()
    balanced()
