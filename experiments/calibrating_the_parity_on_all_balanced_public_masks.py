"""Compute a distribution on signed loop positions from public clauses.

Balanced masks are tested in the recovered quotient, not on input names.
Exact rational weights, one bounded draw, fresh fair mask on overflow.
The arity bound and c are fixed parameters of the reader.
"""
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate
from math import ceil, comb, gcd, isqrt, lcm

from choosing_after_projection_on_the_legal_public_fibres import (
    Cut, parity, project, read,
)


def radial(N,j):
    R = isqrt(N*j)
    assert R*R==N*j
    w = [comb(N,i)*(R+2*i-N)**(2*j) for i in range(N+1)]
    norm = Fraction(sum(w),1<<N)
    corr = Fraction(sum((N-2*i)*u for i,u in enumerate(w)),N<<N)
    return R,norm,corr


def sign(a,t):
    return 1-2*parity(a&t)


def primitive(w):
    scale = lcm(*(x.denominator for x in w))
    a = [int(x*scale) for x in w]
    g = gcd(*a)
    assert g and min(a)>=0
    return [x//g for x in a]


@dataclass
class Law:
    groups: tuple
    vectors: tuple
    j: int
    target: Fraction
    initial: Fraction
    energy: Fraction
    cdf: list

    @property
    def width(self):
        return (self.cdf[-1]-1).bit_length()

    def draw(self,bits):
        # Uniform fallback has zero mean against all nonzero vectors.
        r = bits(self.width)
        if r>=self.cdf[-1]:
            return bits(len(self.groups))
        return bisect_right(self.cdf,r)

    def cut(self,bits):
        a = self.draw(bits)
        return Cut(sum(block for i,block in enumerate(self.groups)
                       if (a>>i)&1),(),0)


def calibrated(groups,vectors,j):
    N,M = len(vectors),len(groups)
    V = set(vectors)
    if (not N or M%2 or len(V)!=N or 0 in V or
        any(i^t in V for i in V for t in V)):
        return
    R,norm,corr = radial(N,j)
    target = corr/norm
    if -48*N*target<R:
        return
    q = comb(M,M//2)
    w = [Fraction(0)]*(1<<M)
    for a in range(1<<M):
        if a.bit_count()==M//2:
            S = sum(sign(a,u) for u in vectors)
            w[a] = (R-S)**(2*j)/(q*norm)
    mass = sum(w)
    if mass>2:
        return
    err = [sum(t*sign(a,u) for a,t in enumerate(w))-target for u in vectors]
    ss = sum(x*x for x in err)
    if ss>1:
        return
    for a in range(1<<M):
        h = sum(e*sign(a,u) for e,u in zip(err,vectors))
        w[a] += (1-h/2)**2/(1<<M)
    assert sum(w)==mass+1+ss/4
    assert all(sum(t*sign(a,u) for a,t in enumerate(w))==target for u in vectors)
    return Law(groups,vectors,j,target,mass,ss,list(accumulate(primitive(w))))


def quotient(P,cap):
    """Recover the partition only if the whole difference space matches."""
    if P is None or not P.representatives or P.unsafe or len(P.images)!=len(P.representatives):
        return
    cells = {}
    for i,t in enumerate(P.loops):
        v = project(P.directions,1<<i)
        cells.setdefault(v,[]).append(i)
    M = len(cells)
    if (not M or M%2 or M+len(P.directions)!=len(P.loops)
        or len(set(map(len,cells.values())))!=1 or 1<<M>cap):
        return
    parts = [sum(1<<i for i in cell) for cell in cells.values()]
    if any(parity(p&v) for p in parts for v in P.directions.values()):
        return
    physical = tuple(sum(1<<(P.loops[i]-1) for i in cell) for cell in cells.values())
    V = tuple(sorted(sum(parity(p&v)<<a for a,p in enumerate(parts)) for v in P.images))
    return physical,V


def certificate(n,P,c):
    c = Fraction(c)
    C = 1<<(3*ceil(c)+6)
    q = quotient(P,n**(2*C))
    if q is None:
        return
    groups,V = q
    N = len(V)
    if N&(N-1):
        return
    j = 1 if (N.bit_length()-1)%2==0 else 2
    limit = len(P.loops)
    if (256*(1+c)*j)**2>limit:
        return
    while (256*(1+c)*4*j)**2<=limit:
        j *= 4
    return calibrated(groups,V,j)


def choose(n,H,bits,c):
    """For a fixed positive rational c. Declines use the earlier law."""
    c = Fraction(c)
    power = ceil(2*c)+3
    try:
        P = read(n,H,power=power)
        if P is not None:
            gain = certificate(n,P,c)
            return gain.cut(bits) if gain is not None else P.cut(n,bits)
    except (AssertionError, ValueError, IndexError, TypeError, KeyError, ZeroDivisionError):
        pass
    return Cut(bits(n),(),0)
