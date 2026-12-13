"""Exact estimates for a fixed positive miss fraction, order 20.

The only hidden choice in the proof is a path of matrix contractions.
The algorithm enumerates one-dimensional public fibers of the point set.
"""

from fractions import Fraction as F
from math import isqrt
from collections import Counter
from itertools import product

from charging_missed_public_chains_to_incident_points import B, CORRELATION, M
from near_uniform_protected_syndromes_by_affine_sampling import Field

PRICE = F(3,10)
LIMIT = F(272,10000)
UNIT = 10**6
CASES = ((F(1,4), F(1,250000), F(2,5), F(2,1000)),
         (F(9,25), F(1,10**8), F(12,25), F(1,10000)))


def order_rank(j):
    return max(1,j-9)


def survive(j):
    return 2*B*(1-F(1,2**(order_rank(j)+1)))


def upper(a,steps):
    # Increase the mean after conditioning on a nonzero form of a selection.
    # On [0,.98] the scalar majorant is increasing. Each step rounds up.
    rho = CORRELATION/(2*B)
    assert rho==F(16,125)
    x = -int((-a*UNIT)//1)
    for _ in range(steps):
        assert 0<=x<=980000 and 4*98*2*125**2 > 16**2*100**2
        sq = x*(UNIT-x)*rho**2
        bump = 1+isqrt(sq.numerator//sq.denominator)
        assert bump*bump >= sq
        x += bump
    return F(x,UNIT)


def first(den,eps,cut,root):
    assert root*root==eps and den<cut and den<=F(1,2)
    floor = F(99,200)
    assert F(65536-M+1,2*65536)>floor>cut+root
    # Pairwise independent incidence density and charged uncovered symbols.
    a = den*(1-den)/(M*(cut-den)**2)
    p = eps/(M*(floor-cut-root))
    assert a+PRICE*p/B**19 < LIMIT
    return a,p


def cover_stop(j,alpha,err):
    r = order_rank(j)
    # The image lives on tau=1 in r dimensions. Isolate one selected term.
    assert r==1 or r+1<=j
    collision = (2**(r-1)-1)*((1-B)/(2*B))**(j-1)
    assert F(63,64)-collision>F(98,100)
    lifted = upper(alpha,j-1)+err/B**(j-1)
    assert lifted<F(98,100)
    return lifted


def estimates():
    assert B==F(63,128) and M==649
    for params in CASES:
        a,p = first(*params)
        stop = cover_stop(20,a,p)
        print("cap, omissions, a, p, potential, stop",params[0],params[1],
              *map(float,(a,p,a+PRICE*p/B**19,stop)))
    pay = LIMIT
    worst = F(0)
    for j in range(19,1,-1):
        pay /= survive(j+1)
        stop = cover_stop(j,pay,pay*B**19/PRICE)
        worst = max(worst,stop)
        print("j, rank cap, potential, lifted",j,order_rank(j),float(pay),float(stop))
    pay /= survive(2)
    assert pay<F(63,64) and PRICE>B**19
    print("worst descendant, terminal cap",float(worst),float(pay))


def selections():
    # Block choices {0,1} and {2,3}, forbidden pair (1,3).
    # The three legal words XOR to 10, the fourth (illegal) choice.
    labels = (5,9,6)
    assert labels[0]^labels[1]^labels[2]==10
    field = Field(256)
    q = field.q
    counts = Counter()
    for x,h in product(range(q),repeat=2):
        form = field.form(x,h,4)
        counts[sum(((form&v).bit_count()%2)<<i for i,v in enumerate(labels))]+=1
    assert sum(counts.values())==q**2
    # Count all 19 consecutive scalar axes exactly, retaining every overlap.
    for mask in (1,3,7):
        live = {mask:1}
        for _ in range(19):
            new = Counter()
            for key,count in live.items():
                for hit,n in counts.items():
                    new[key&hit] += count*n
            live = new
        assert sum(live.values())==q**38
        active = sum(n for key,n in live.items() if key&1)
        collision = F(active-live[1],active)
        assert collision< F(1,10000)
        # Final field polynomial is that of the XOR of the live vectors.
        roots = Counter()
        for key,count in live.items():
            v = 0
            for i,w in enumerate(labels):
                if (key>>i)&1:
                    v ^= w
            root = sum(field.eval([(v>>j)&1 for j in range(4)],a)==0 for a in range(q))
            roots[root] += count
        assert all(root<=3 or root==q for root in roots)
        p = F(sum((q-z)*cnt for z,cnt in roots.items()),q**39)
        print("selected mask, field fraction, overlap",mask,float(p),float(collision))
        if mask==7:
            assert F(3,10**6) < p < F(6,10**6) and collision>0


if __name__=="__main__":
    estimates()
    selections()
