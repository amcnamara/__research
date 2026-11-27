"""Exact controls for independent rounding and the spectral comparison inequality."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def loss(triples,x):
    return sum(len({x[i]*a for i,a in row})==1 for row in triples)


def raw_mean(triples,x):
    return sum(Fraction(1,4)*(1+sum(x[i]*x[j]*a*b for (i,a),(j,b) in combinations(row,2)))
               for row in triples)


def check_rounds():
    rng=Random(371)
    scopes=list(combinations(range(5),3))
    for _ in range(48):
        triples=[list(zip(scope,(rng.choice((-1,1)) for _ in scope)))
                 for scope in rng.sample(scopes,8)]
        x=[Fraction(rng.randint(-4,4),4) for _ in range(5)]
        mean=raw_mean(triples,x)
        weighted=0
        for s in product((-1,1),repeat=5):
            w=1
            for a,b in zip(x,s):
                w*=(1+a*b)/2
            weighted+=w*loss(triples,s)
        assert weighted==mean
        for i in range(5):
            x[i]=min((-1,1),key=lambda v:raw_mean(triples,x[:i]+[v]+x[i+1:]))
        assert loss(triples,x)<=mean


def check_modes():
    total=0
    for r in (2,3,4):
        n=2*r
        rows=[[(i,1) for i in t] for t in combinations(range(n),3)
              if min(t)<r<=max(t)]
        m=len(rows)
        eps=Fraction(2,3*(r-1))
        for s in product((-1,1),repeat=n):
            mu=Fraction(sum(s),n)
            side=Fraction(sum(s[:r])-sum(s[r:]),n)
            residual=1-mu**2-side**2
            q=2*mu**2-Fraction(2,3)*side**2-eps*residual
            assert (2+3*q)*m/8==loss(rows,s)
            for z in (Fraction(-1),Fraction(0),Fraction(1)):
                # The coordinate uses the part eigenvector before the sqrt(2/3) scaling.
                proxy=2*mu**2+Fraction(2,3)*(z*z-2*z*side)
                assert proxy-q==Fraction(2,3)*(z-side)**2+eps*residual
            total+=1
    return total


if __name__=='__main__':
    check_rounds()
    print(f"48 independent-rounding instances and {check_modes()} exact spectral "
          "word comparisons passed.")
