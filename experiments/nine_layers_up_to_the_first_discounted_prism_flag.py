"""Exact calculations for one discounted boundary.

A pair of fractions denotes an outward enclosure throughout. At an ordinary
site all five slots may be active, or fewer via zero-activity padding.
"""
from fractions import Fraction as F
from math import floor,ceil,isqrt

D = 10**12


def down(x):
    return F(floor(x*D),D)


def up(x):
    return F(ceil(x*D),D)


def f(x,d=5,w=1):
    return w/(1+x)**d


def ordinary(h):
    profile = [(F(1,32),F(1,32),F(1),F(1))]
    for _ in range(h):
        a,b,c,d = profile[-1]
        profile.append((down(f(d)),up(f(c)),down(f(b)),up(f(a))))
    return profile


def prove(h,s,units):
    """Test the cut inequality with a slightly larger discounted cap .502."""
    data = ordinary(h)
    v,w = s,s
    exponents = [s]
    for a,b,c,d in reversed(data[:-1]):
        assert 0<v<=w<=1 and c>F(502,1000)
        j = floor(v*1000)
        assert ((1+c)/F(1502,1000))**j >= (1+b)**1000
        v,w = (down(a*(1+d)/((1+a)*d*w)),up(b*(1+c)/((1+b)*c*v)))
        exponents.append(v)
    assert 0<v<=w<=1
    a,b,c,d = data[-1]
    slope = s*c/b
    k = F(1+isqrt(floor(slope*D*D)),D)
    intercept = units*(1-s)*d+F(2-units,2)
    assert k*k>=slope>1+intercept
    # Use the smaller slope for the upper bound on c. Only round up the numerator.
    width = (k-1)**2/(slope-1-intercept)
    assert width< (F(497081,10**6) if units==2 else F(499285,10**6))
    print("height,unit roots,theta numerators / 1000",h,units,
          [floor(z*1000) for z in exponents])
    print("lower slope,upper intercept,width",float(slope),float(intercept),up(width))


def end(d,w,h,fan):
    """One marked arm. Beyond radius h use d children per terminal
    or hang exactly as many vertices in one long path at one terminal.
    """
    if fan:
        x = f(w,d,w)
        base = changed = down(x),up(x)
    else:
        base = (w,w)
        # Unknown first path vertex has odds between zero and w.
        changed = (down(w/(1+w)),w)
    for _ in range(h):
        a,b = base
        p,q = changed
        base = down(f(b,d,w)),up(f(a,d,w))
        changed = down(f(b,d-1,w)/(1+q)),up(f(a,d-1,w)/(1+p))
    return changed


def lower(h,d,w):
    bounds = []
    for fan in (False,True):
        a,b = end(d,w,h,fan)
        c,e = end(5,F(1),h,fan)
        bounds.append((1/(1+b+e),1/(1+a+c)))
    lower,upper = sorted(bounds)
    gap = upper[0]-lower[1]
    size = sum((k**(h+2)-1)//(k-1) for k in (5,d))
    weighted = 0 if w==1 else (d**(h+2)-1)//(d-1)
    print("common ball,sites,cells,gap",h,size,2*(size-1)+weighted,down(gap))
    return gap


def patterns():
    for pattern in ((5,),(6,),(5,6),(5,5,6),(5,6,6)):
        rows = []
        for h in (8,160):
            profile = [pattern[i%len(pattern)] for i in range(h+1)]
            # In the all-six test both roots have activity 1/2.
            t = profile[-1]
            lo,hi = F(1,1<<(2*t-5)),F(1,1<<(t-5))
            for t in reversed(profile[:-1]):
                w = F(1,1<<(t-5))
                lo,hi = down(f(hi,t,w)),up(f(lo,t,w))
            rows.append(float(1/(1+2*lo)-1/(1+2*hi)))
        print("regular examples",pattern,rows)


if __name__=="__main__":
    prove(8,F(37,100),2)
    prove(9,F(369,1000),1)
    assert lower(7,5,F(1))>F(5002169,10**7)
    assert lower(8,20,F(1,2))>F(5004743,10**7)
    patterns()
