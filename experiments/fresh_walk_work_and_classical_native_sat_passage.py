"""Aggregate and clean outcomes under a reloaded uniform heat bath.

Exact arithmetic except for one positive start ratio per sector, rounded
down with a certified absolute error below 2^-512.
"""

from fractions import Fraction as F
from math import comb, isqrt
from itertools import product

from the_uniform_walk_on_four_received_syndromes import (
    COLD, HOT, kernels, sectors, unnormalized
)


RATE = (F(272774187555981108,1<<59),)*2+(F(272774187555889926,1<<59),)*2
SIZE = range(4)
UNIT = 1 << 512
EPS = F(64, UNIT)


def root(x):
    assert F(0)<=x<4
    v = F(isqrt(x.numerator*UNIT*UNIT//x.denominator),UNIT)
    assert v*v<=x<(v+F(1,UNIT))**2
    return v


def probabilities(power,damaged):
    out = [power**(a*(63-damaged)+(1-a)*damaged+b) for a,b in product((0,1),repeat=2)]
    return tuple(x/sum(out) for x in out)


def matrices(c):
    P = []
    for x in SIZE:
        row = [F() for _ in SIZE]
        for j in (1,2,3):
            y = x^j
            row[y] = (59 if j==3 else 1)*c[y]/(122*(c[x]+c[y]))
        row[x]=1-sum(row)
        assert row[x]>=F(1,2)
        P.append(row)
    assert all(P[i][j]*c[i]==P[j][i]*c[j] for i,j in product(SIZE,repeat=2))
    B = [[2*P[i][j]-int(i==j) for j in SIZE] for i in SIZE]
    return P,B


def advance(p,P):
    return tuple(sum(p[x]*P[x][y] for x in SIZE) for y in SIZE)


def score(p):
    return sum(a*b for a,b in zip(p,RATE))


def mix(*terms):
    return tuple(sum(a*p[x] for a,p in terms) for x in SIZE)


def audit(damage,length,diagonal):
    mu,c = probabilities(HOT,damage),probabilities(COLD,damage)
    f = tuple(root(z/w) for z,w in zip(mu,c))
    P,B = matrices(c)
    full = {s:[F() for _ in SIZE] for s in (-1,1)}
    clean = {s:[F() for _ in SIZE] for s in (-1,1)}
    for r in range(60 if diagonal else 1):
        # The free bits are the common positions of the two masks.
        share = F(comb(59,r),2**59) if diagonal else F(1)
        edges = {k:[(y,a,P[k][y]*(1+a*F(59-2*r,59))/2 if k^y==3 else P[k][y])
                    for y in SIZE for a in ((1,-1) if k^y==3 else (1,))] for k in SIZE}
        assert all(sum(w for _,_,w in row)==1 for row in edges.values())
        for col in (SIZE if diagonal else (None,)):
            if col is None:
                t,scale = f,share
            else:
                t = [F(y==col) for y in SIZE]
                scale = share*mu[col]/c[col]
            g = [sum(q*a*t[y] for y,a,q in edges[x]) for x in SIZE]
            for x in SIZE:
                z = []
                for y,a,q in edges[x]:
                    out = a*t[y] if length==1 else 2*a*g[y]-t[x]
                    z.append((out,q))
                for sign in (-1,1):
                    v = [(t[x]+sign*b,q) for b,q in z]
                    full[sign][x] += c[x]*scale*sum(q*b*b for b,q in v)/4
                    clean[sign][x] += c[x]*scale*sum(q*b for b,q in v)**2/4
    # Compare the full retained-work calculation against the earlier
    # Chebyshev recurrence at the actual two weights.
    initial,Pfloat = kernels(damage)
    check = unnormalized(Pfloat,initial,(length,),59,diagonal)
    tol = F(0) if diagonal else EPS
    for sign in (-1,1):
        assert all(0<=clean[sign][x]<=full[sign][x] for x in SIZE)
        assert all(abs(check[length,sign,x]-float(full[sign][x]))<1e-12 for x in SIZE)
        print("   sign, clean, other, joint clean pass, joint other pass",sign,
              float(sum(clean[sign])),float(sum(full[sign])-sum(clean[sign])),
              float(score(clean[sign])),float(score(full[sign])-score(clean[sign])))
    both = mix((1,full[1]),(1,full[-1]))
    both_clean = mix((1,clean[1]),(1,clean[-1]))
    assert abs(sum(both)-1)<=tol
    pk = advance(mu,P)
    blind = mix((F(1,2),mu),(F(1,2),pk if length==1 else advance(pk,P)))
    if length==1:
        assert all(abs(both[x]-blind[x])<=tol for x in SIZE)
        assert all(both_clean[x]<=blind[x]+tol for x in SIZE)
    else:
        # After the positive start use the universal signed price as well.
        pb = advance(mu,B)
        upper = mix((F(5,4),mu),(F(1,4),pb),(F(3,2),advance(pb,P)))
        assert sum(upper)==3
        assert all(both[x]<=upper[x]+tol for x in SIZE)
        delta = score(both)-score(blind)
        direct = score(both)-score(mu)
        public = score(pb)-score(mu)
        extra = score(both)-score(advance(pk,P))
        assert delta>tol if not diagonal else delta<0
        assert public>direct+tol
        print("   two-step differences vs hold-or-scan, direct, two lazy. One nonlazy vs direct",
              *(float(q) for q in (delta,direct,extra,public)))
        if not diagonal and damage==31:
            assert F(119,10**21)+tol<delta<F(1191,10**22)-tol
            assert F(7,10**23)+tol< -extra <F(8,10**23)-tol
        if diagonal and damage==31:
            assert -F(848,10**19)<delta<-F(847,10**19)
    return both


def main():
    for layout in (False,True):
        assert tuple(sectors(layout))==tuple(map(float,RATE))
    for j,c,d in product((0,31),(1,2),(False,True)):
        print("damage, steps, diagonal",j,c,d)
        audit(j,c,d)


if __name__=="__main__":
    main()
