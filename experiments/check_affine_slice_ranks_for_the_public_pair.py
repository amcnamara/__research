"""Exact census of affine address proposals, accounting for every possible lift."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from random import Random

from near_uniform_protected_syndromes_by_affine_sampling import parameters
from decode_affine_prism_by_all_incident_lines import proved_rate
from deterministic_tensor_lists_for_affine_prism_votes import BASE,TARGET


def volume(m,q):
    return sum(comb(m,j) for j in range(min(q,m)+1))


def bound(n,t,image,sigma,directions,base):
    """Preimage information sets outside each possible difference support."""
    b = n-(len(set(image)).bit_length()-1)
    r = len(directions).bit_length()-1
    assert len(directions)==1<<r
    kernel = [x for x,s in enumerate(image) if s in directions]
    assert len(kernel)==1<<(r+b)
    ball = {s for x,s in enumerate(image) if x.bit_count()<=t}
    hits = sum((s^base in ball and s^base^sigma in ball) for s in directions)
    actual = F(hits,1<<r)
    tail = 0
    best = None
    for z,v in enumerate(image):
        if v!=sigma or z.bit_count()>2*t:
            continue
        j = z.bit_count()
        outside = {x & ~z for x in kernel}
        u = len(outside).bit_length()-1
        assert len(outside)==1<<u
        block = j+u-r-b
        assert 0<=block<=j
        excess = r+b+block-2*t
        assert excess==u-(2*t-j)
        best = min(best,excess) if best is not None else excess
        tail += F(volume(u,t-(j+1)//2),1<<u)
    assert actual<=2**b*tail
    assert (tail>0)==any(s^sigma in ball for s in ball)
    return (b,r,best is None,actual>0)


def finite():
    # Square cubic incidences, both full and with pairs of coincident columns.
    n = 8
    rng = Random(217)
    cov = Counter()
    for lengths in ((8,),(3,5),(4,4)):
        rows = []
        for length in lengths:
            start = len(rows)
            for j in range(length):
                rows.append(sum(1<<(start+(j+h)%length) for h in range(3)))
        assert len(rows)==n and all(r.bit_count()==3 for r in rows)
        assert all(sum(r>>j&1 for r in rows)==3 for j in range(n))
        img = [sum(((x&r).bit_count()%2)<<i for i,r in enumerate(rows))
               for x in range(1<<n)]
        for repeat in range(4):
            a = {0}
            order = sorted(set(img)-{0})
            rng.shuffle(order)
            for s in [0]+order:
                if s and s in a:
                    continue
                a |= {x^s for x in a}
                for sigma in set(img):
                    cov[bound(n,n//8,img,sigma,a,rng.choice(img))] += 1
                if len(a)==len(order)+1:
                    break
    print("affine shuffles, nullities, NO trials, nonempty hits",
          sum(cov.values()),sorted({r[0] for r in cov}),
          sum(v for k,v in cov.items() if k[2]),sum(v for k,v in cov.items() if k[3]))


def coordinate_count(r,t,d,h):
    # Coordinate slice through zero on the invertible cyclic lift.
    # d is the distance between the centers, h the included differences.
    return sum(comb(h,i)*volume(r-h,t-max(i,d-i)) for i in range(h+1))


def extremes():
    for m in (1,2,4,8,16,32):
        n,t,d = 32*m,4*m,2*m
        assert n%3
        # Circulant rows (j,j+1,j+2) have only the zero kernel if 3∤n.
        p = [F(coordinate_count(r,t,d,h),1<<r)
             for r,h in ((2*t,d),(2*t,0),(3*t,d),(4*t,d))]
        assert p[0]>F(1,3) and p[1]<p[0]
        print("N, aligned 2t, missed 2t, aligned 3t, aligned 4t",n,*map(float,p))
    assert p[1]<F(1,10**15)


def registered():
    for labels in (123,63366):
        d,m,q,B = parameters(labels,F(1,100))
        assert (d,m)==(20,649)
        alpha = BASE**d
        minimum = (1-F(m-1,q))*m*alpha/(1+2*(m-1)*alpha)
        _,radius = proved_rate(F(31,32)*2*TARGET*BASE**(d-2),m,q)
        eta = F(m,2**d)
        assert F("0.00044")<minimum<=eta<F("0.00062")<F("0.00065")<3*minimum/2
        assert radius>F("0.00070991")
        # With all coordinates on a true lift included, the limiting
        # anti-concentration correction is below 0.04, even at finite sizes.
        k = B**2
        aux = 3000*B**2
        j = eta*B*k+aux
        h = B*k//4-j
        assert j*399<h and h>10**8
        assert (F(36,1000)**2)*2*h>=j
        assert (F(1,1000)**2)*h>=2
        print("L,Q,minimum,selection,radius",labels,q,float(minimum),float(eta),float(radius))


if __name__=="__main__":
    finite()
    extremes()
    registered()
