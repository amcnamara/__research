"""Tests of bounded-degree aggregation and amplification of correlation signs."""

from fractions import Fraction
from itertools import product
from math import atanh, tanh
from random import Random


def combine(t, x, y):
    return t*(x+y)/(1+t*t*x*y)


def terminal_check():
    checked = 0
    for t0,x,y in product((Fraction(-1,3),Fraction(-1,7)),
                           (Fraction(-2,3),Fraction(0),Fraction(4,5)),
                           (Fraction(-3,5),Fraction(1,4))):
        totals = {}
        for left,right in product((-1,1),repeat=2):
            z = 0
            for a,b,c,d in product((-1,1),repeat=4):
                z += ((1+t0*left*a)*(1+x*a*b)*(1+t0*b*right)*
                      (1+t0*left*c)*(1+y*c*d)*(1+t0*d*right))
            totals[left,right] = z
        corr = sum(l*r*w for (l,r),w in totals.items())/sum(totals.values())
        assert corr == combine(t0*t0,x,y)
        checked += 1
    return checked


def weak_tree(xs, t, delta):
    leaves = [delta*x for x in xs]
    while len(leaves)>1:
        leaves = [combine(t,leaves[k],leaves[k+1]) for k in range(0,len(leaves),2)]
    return leaves[0]


def compare_trees():
    rng = Random(1638)
    c = 0
    for depth in range(8):
        for _ in range(24):
            delta, t = .1, 1/9
            xs = [rng.uniform(-1,1) for _ in range(2**depth)]
            answer = weak_tree(xs,t,delta)
            error = abs(answer/(2*t)**depth - delta*sum(xs)/len(xs))
            assert error <= t*t*delta**3/((1-t*t*delta*delta)*(1-4*t*t))+1e-13
            c += 1
    return c


def full_tree(yes, rng):
    # Synthetic leaves in range with exactly mean -1/3 (YES) or -1/6 (NO).
    xs = []
    center = -1/3 if yes else -1/6
    for _ in range(12):
        d = rng.uniform(-.5,.5)
        xs.extend([center+d,center-d])
    theta = 1/3
    block = []
    for z in xs:
        if rng.randrange(2):
            block.extend([z,0,0])
        else:
            unsigned = -z
            block.extend([-theta*unsigned]*3)
    H = -1/4
    block.extend([theta**2]*round(-len(xs)*H/theta**2))
    block.extend([0]*((1 << (len(block)-1).bit_length())-len(block)))
    t = theta**2
    value = weak_tree(block,t,t)
    assert (value<0)==yes
    strong = tanh(20*atanh(t))**2
    assert strong >= .9
    levels = 0
    while abs(value) < .75:
        value = combine(strong,value,value)
        levels += 1
    assert (value<0)==yes and levels < 100
    return levels


if __name__ == '__main__':
    rng = Random(325)
    levels = [full_tree(yes,rng) for yes in (True,False) for _ in range(16)]
    print(f"{terminal_check()} exact two-terminal tables, {compare_trees()} weak error bounds, "
          f"32 centered lists with final magnitude above 3/4 in at most {max(levels)} strong levels.")
