"""Check the index layer for the growing signed address comparison.

The large cases cover the complete matrix of flips at all monomial images,
before compiling the protected field circuit. Test the affine side-channel
comparison separately on a small unrestricted domain.
"""

from itertools import product
from math import comb
from random import Random
from fractions import Fraction as Q
from removing_hidden_products_and_periods_of_the_public_diagonal import (
    reduced, parity,
)
from filtering_the_public_prefix_before_choosing_its_difference import impose,solve


def transform(values):
    n = len(values)
    assert n & (n-1)==0
    v = values.copy()
    bit = 1
    while bit < n:
        for j in range(n):
            if j&bit:
                v[j] ^= v[j^bit]
        bit *= 2
    return v


def toggles(k,x,s):
    mask = (1<<s)-1
    y = 0
    for _ in range(2*k):
        y ^= 1<<(x&mask)
        x >>= s
    assert not x
    return y


def growth(k,seed):
    rng = Random(seed)
    s = (k*k-1).bit_length()
    d = 1<<s
    ell = 2*k*s
    e = (2*ell).bit_length()
    q = (1<<e)-1
    assert d>=q>=2*ell
    # The constant column is at 0. Each other column corresponds to a
    # nonempty subset and is used precisely when that monomial is one.
    cols = [rng.getrandbits(ell) for _ in range(q+1)]
    modes = transform(cols)
    assert transform(modes)==cols
    # Surjectivity on the unrestricted first q address bits.
    assert len(reduced(ell,cols[1:]))==ell
    for j in [0,q]+[rng.getrandbits(e) for _ in range(8)]:
        x = 0
        for i,y in enumerate(cols):
            if i&j==i:
                x ^= y
        assert x==modes[j]
    changes = [toggles(k,x,s) for x in modes]
    assert all(y and y.bit_count()%2==0 for y in changes)
    rows = {}
    for y in changes:
        impose(rows,y,1)
    mask = solve(rows,0)
    assert len(rows)==q+1
    assert all(parity(mask&y)==1 for y in changes)
    print('growing',k,d,ell,q+1,len(rows),mask.bit_count(),
          min(y.bit_count() for y in changes),
          sum(y.bit_count()==2*k for y in changes),flush=True)


def observation(x):
    # One random side label from a list of four. The statistic can
    # depend on all five address bits, including the two spare bits.
    return tuple(((x&3)^((x>>3)&j)^((x>>2)&2)) for j in range(4))


def side():
    # All 2^(2*4) affine maps of three main coordinates into two bits.
    # Keep the last two address coordinates free. Scale masses by 128.
    n,m,q,h = 32,4,8,4
    assert all(0<=z<h for x in range(n) for z in observation(x))
    ideal = [sum(observation(x).count(j) for x in range(n)) for j in range(h)]
    squared = total = worst = 0
    for a,b in product(range(16),repeat=2):
        counts = [[0]*h for _ in range(m)]
        for x in range(n):
            u = 1 + 2*(x%q)
            j = parity(a&u)+2*parity(b&u)
            for t in observation(x):
                counts[j][t] += 1
        diff = [m*counts[j][t]-ideal[t] for j,t in product(range(m),range(h))]
        squared += sum(z*z for z in diff)
        total += sum(map(abs,diff))
        worst = max(worst,sum(map(abs,diff)))
    scale = m*n*4
    l2 = Q(squared,scale**2*256)
    l1 = Q(total,scale*256)
    assert l2<=Q(1,q) and l1**2<=m*h*l2
    # A side bit formed from the map *after* seeing it discloses
    # the first output exactly on all 14 nonconstant choices.
    bad = 0
    for a in range(2,16):
        assert sum(parity(a&(1+2*x)) for x in range(8))==4
        bad += 1
    print('side',l2,l1,Q(worst,scale),'late leakage',bad,flush=True)


def dependence():
    # Compare the counting formula with the exact frequency of a
    # vanishing binary sum. The number of steps in the sum is 2kj.
    for d in (4,8,16):
        walks = [1]+[0]*d
        for length in range(1,41):
            walks = [((d-w+1)*walks[w-1] if w else 0)
                     + ((w+1)*walks[w+1] if w<d else 0)
                     for w in range(d+1)]
            if length%2:
                continue
            spectral = sum(comb(d,i)*(d-2*i)**length for i in range(d+1))
            assert spectral==(1<<d)*walks[0]
            assert walks[0]**2 <= (length*d)**length
    print('returns',60,flush=True)


if __name__=='__main__':
    side()
    dependence()
    growth(128,20042)
