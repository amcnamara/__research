"""Finite endpoint charges on the actual grid and an ordered one-wire example."""

from fractions import Fraction as F
from math import comb, prod
from signed_subsets_in_a_cubic_transmission_test import interpolation


def val(n,d,x):
    # Forward difference on the grid with endpoint zero terms omitted.
    return sum((-1)**(d-i)*comb(d,i)*comb(x+i,d)*comb(n+d-x-i,d)
               for i in range(d+1))


def row(n,k):
    w = [F(0)]*(n+1)
    r = F(1)
    for d in range(k+1):
        g = [val(n,d,x) for x in range(n+1)]
        assert g[0]==comb(n,d)
        assert all(sum(u*x**h for x,u in enumerate(g))==0 for h in range(d))
        norm = comb(2*d,d)*comb(n+d+1,2*d+1)
        assert sum(u**2 for u in g)==norm
        step = F(g[0]**2,norm)
        assert step==r*(1-F(n-d,n+d+1))
        r -= step
        w = [v+F(g[0]*u,norm) for v,u in zip(w,g)]
    assert w[0]==sum(x**2 for x in w)==1-r
    for d in range(k+1):
        assert sum(v*x**d for x,v in enumerate(w))==int(d==0)
    return w,r


def cut(x,i):
    # Index zero is a protected level. The rest have adjacent symmetrizations.
    y = x[:]
    y[i]=y[i+1]=(x[i]+x[i+1])/2
    return y


def line(n):
    # n alternating sends of one register of dimension n+2. Success compares
    # a left-end initial ray plus a protected level to the opposite endpoint.
    # The square roots enter only as products since the two spaces decouple.
    p = F(1,2**n+1)
    start = [p,1-p]+[F(0)]*n
    def accept(v):
        return v[0]-v[-1]
    assert cut(cut(start,1),2) != cut(cut(start,2),1)
    for mask in range(1 << n):
        v = start
        for i in range(n):
            if mask >> i & 1:
                v = cut(v,i+1)
        assert accept(v) == (0 if mask==(1 << n)-1 else p)
    # Ordered insertion polynomial, calculated by propagating each coefficient.
    coeff = [start]
    for i in range(1,n+1):
        old = coeff
        coeff = [[F() for _ in start] for _ in range(len(old)+1)]
        for d,v in enumerate(old):
            u = cut(v,i)
            for j,a in enumerate(u):
                coeff[d][j] += a
                coeff[d+1][j] += v[j]-a
    f = [accept(y) for y in coeff]
    assert f==[0]+[(-1)**(d+1)*p*comb(n,d) for d in range(1,n+1)]
    assert (sum((-1)**j*x for j,x in enumerate(f)))**2<=1
    assert sum(x*x for x in f)<=1
    w,r = row(n,n-1)
    assert sum(x*y for x,y in zip(w,f)) == (1-r)*p
    assert (1-r)*p*p <= r
    return p*p


def bounds(n,k):
    r = prod(F(n-i,n+i+1) for i in range(k+1))
    return r/(1-r)


if __name__=="__main__":
    print("exact kernels",sum(bool(row(n,k)) for n in range(1,25) for k in range(n)))
    print("ordered successful masses",*[line(n) for n in (2,3,4,7,12)])
    for k in (2,8,32,128):
        # Explicit sparse interpolation, no numerical linear optimization.
        n = 2*k*k
        w = interpolation([1]+[2*i*i for i in range(1,k+1)])
        total = sum(map(abs,w.values()))
        assert total <= 7
        print("n,k,actual success, gram cap",n,k,
              round(float(1/total**2),9),round(float(bounds(n,k)),9))
    for n,k in ((1024,128),(8192,480),(32768,1024)):
        print("n,k,upper on squared discrepancy",n,k,f"{float(bounds(n,k)):.9g}")
