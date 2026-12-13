"""Rational certificates. All endpoints below are vacancy probabilities unless stated."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets
from math import ceil,prod

P,Q=F(57655,100000),F(94013,100000)
D=F(13,5)
R=F(1631,1000)
B1,S1=F(8728,10000),F(3,25)
WIDTH=F(4993,10000)
DEPTH=36
SCALE=1<<18


def spread(h):
    return F(16311,10000)**(6 if h==6 else 5)


def gauge(p,q):
    return (1-q)/(1-p),q-D*p


def corners(p,q):
    return ((F(1,2),q-D*(p-F(1,2))),(p,q),(F(1),F(1)))


def layers(c,n):
    for row in multisets(c,n):
        yield tuple(prod(column) for column in zip(*row))


def update(p,q):
    # q_child <= min(d*p_child+b,1-z+z*p_child) with breakpoint (p,q).
    grid=F(10**10)
    assert F(1,2)<=p<q<1 and corners(p,q)[0][1]>=F(1,2)
    assert 0<gauge(p,q)[0]<1
    b=ceil(grid*max(1/(1+x)-D/(1+y) for x,y in layers(corners(p,q),5)))/grid
    # With b negative the cleared condition is convex in each single input.
    assert b<0
    m=(p/q)**5
    d=D*p/q-1
    assert d>0

    def safe(z):
        constant=m+p**5-z*(1+p**5)
        slope=m*d-(1-z)*p**5
        return constant>=0 and (slope>=0 or slope*slope<=2*constant*m*d*(1+d))

    lo,hi=0,grid.numerator
    while hi-lo>1:
        k=(lo+hi)//2
        if safe(k/grid):
            lo=k
        else:
            hi=k
    z=lo/grid
    assert 0<z<1 and safe(z)
    a=(1-z-b)/(D-z)
    return a,b+D*a


Z,B=gauge(P,Q)
XC=(corners(P,Q)[0],(P,Q),
    ((B1-1+Z)/(Z-S1),B1+S1*((B1-1+Z)/(Z-S1))),
    ((F(32,33)-B1)/S1,F(32,33)))
YC=tuple(layers(corners(P,Q),5))


def unit_layers():
    p,q=F(1,2),F(32,33)
    for _ in range(DEPTH-1):
        p,q=update(p,q)
    z,b=gauge(p,q)
    assert z>=Z and b<=B
    assert max((1+y)/(1+x) for x,y in layers(corners(P,Q),6))<=R
    assert 0<S1<Z<1 and D*P/Q>=F(51,32)
    assert all(v==min(B+D*u,1-Z+Z*u,B1+S1*u,F(32,33)) for u,v in XC)
    assert all(x[0]<y[0] for x,y in zip(XC,XC[1:]))
    # Y^32 <= Q^160 (X/P^5)^51 for the two five-child products.
    # To verify 1/(1+X)<=B1+S1/(1+Y), use the smallest X and
    # the largest permitted Y in each dyadic tile.
    grid=1<<15
    i=grid//32
    while 1/(1+F(i,grid))>B1+S1/2:
        cap=S1/(1/(1+F(i,grid))-B1)-1
        assert cap>0 and Q**160*(F(i+1,grid)/P**5)**51<=cap**32
        i+=1
    return p,q,i-grid//32


def mixtures(h,width=WIDTH):
    assert h in (5,6)
    return certify_box(XC,YC+(((F(0),F(0)),) if h==5 else ()),spread(h),width)


def certify_box(vacancies,occupations,k,width):
    # If z is an attainable upper vacancy, certify vacancy at least z-width.
    # For each row, F(z)=q-(1+q*l)z, G(z)=p-(1+p*u)(z-width).
    # f,g denote their respective zeros with f<g, t is the slope ratio.
    rows=[]
    for p,q in vacancies:
        for l,u in occupations:
            g=p/(1+p*u)+width
            f=q/(1+q*l)
            assert f<g
            rows.append((f,g,(1+p*u)/(1+q*l)))
    tests=0
    for f,g,t in rows:
        for r,s,v in rows:
            if g>=r:
                continue
            # A strict lower requirement from row 1 and upper from row 2.
            # v(z-f)(s-z) - kt(z-g)(r-z) >= 0 on the interval [g,r].
            a=k*t-v
            b=v*(s+f)-k*t*(r+g)
            c=k*t*g*r-v*f*s
            tests+=1
            assert (a<=0 or not 2*a*g < -b < 2*a*r or b*b<=4*a*c)
    return len(rows),tests


def certificate():
    p,q,steps=unit_layers()
    for h in range(7):
        assert R**h*F(SCALE+8,SCALE-8)**2<=spread(h)
    assert WIDTH/2+F(2,1<<24)<F(2497,10000)
    print("recursions, breakpoint, 51/32 tiles",DEPTH-1,float(p),float(q),steps)
    for h in (5,6):
        print("outside contacts up to, corners and quadratic comparisons",h,mixtures(h))
    print("width and error",WIDTH,float(WIDTH/2+F(2,1<<24)))


if __name__=="__main__":
    certificate()
