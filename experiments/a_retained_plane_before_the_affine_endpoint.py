"""Rational lower certificate for the plane discount, plus sparse upper controls."""
from fractions import Fraction as F


def chord(x):
    """Convex linear interpolation on nonnegative integers of 2**(-x)."""
    k=x.numerator//x.denominator
    return (1-(x-k)/2)/(1 << k)


def endpoints(j):
    """Check z = 2**j * density over [1,2]. j=12 represents every j>=12."""
    a=1<<j
    sizes=[1<<D for D in range(max(2,j-4),j+5)]
    costs=[s-(0 if j==12 else 4) for s in sizes]
    knots={F(1), F(2)}
    for c in costs:
        if c:
            knots.update(F(i*a,c) for i in range(1,33) if c<i*a<2*c)
    def total(z):
        p=z/a
        return sum(p**3*s*(s-1)*(s-2)*chord(c*p)
                   for s,c in zip(sizes,costs,strict=True))/192
    # On each interval the objective is z^3 times an affine function
    # of nonpositive slope. No interior minimum.
    return len(knots),min((total(z),z) for z in knots)


def certificate():
    n=0
    floor=F(451,10000)
    scores=[]
    for j in range(1,13):
        k,(value,x)=endpoints(j)
        n+=k
        scores.append((value,j,x))
        assert value>floor
    print("endpoint checks",n,"minimum",min(scores),float(min(scores)[0]))


def cleanup(d):
    """Bound after dense/sparse split using only rational quantities."""
    assert d>=64
    eps=F(1,d**3)
    # e^x <= 1/(1-x) when 0<=x<1.
    factor=(1-F(3,1<<(d//2)))*(1-18*d*eps)*(1-32*60*d*eps/(1-60*d*eps))
    return factor*F(451,10000)


def isolated(L):
    """The weaker union bound using only isolated planes, at a breakpoint."""
    assert L>=8 and L&(L-1)==0
    r=F(1,L-4)
    total=sum(r**3*s*(s-1)*(s-2)*(1-r*(s-4)) for s in
              [1<<i for i in range(2,L.bit_length())])
    assert total-F(8,105)==F(4*(17*L**2-89*L+126),105*(L-4)**3)
    return total/192


def sparse_example():
    """An upper control on EXTRA LEAF WEIGHT by an iid retained subset.

    At residual size s, the expected force fee is at least
    2*((1-p/2)^s-(1-p)^s). The count is binomial, for any affine path.
    """
    # Fixed p and finite dimensions suffice. Omit all larger sizes.
    p=F(1,256)
    a,b=1-p/2,1-p
    base=0
    for _ in range(15):
        base+=2*(a-b)
        a,b=a*a,b*b
    cap=(2-base)/p
    assert 0<cap<F(28,100)
    print("extra-weight upper control",float(cap))
    return cap


if __name__=="__main__":
    certificate()
    print("finite guaranteed",float(cleanup(8192)))
    assert cleanup(8192)>F(901,20000)
    for j in range(3,65):
        assert isolated(1<<j)>F(1,2520)
    sparse_example()
