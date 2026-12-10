"""Exact optimized bank increments conditional on fixed free-bundle parities."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product


@cache
def half_bank(partners,marked):
    # A partner value of -1 runs over both false bits; 0/1 is an observed pin.
    # The first false bit of the free endpoint can be prescribed independently.
    table = {(0,0,0):1}
    for j,pin in enumerate(partners):
        after = Counter()
        xs = (marked,) if j==0 and marked!=-1 else (0,1)
        ys = (0,1) if pin==-1 else (pin,)
        for (px,py,n),ways in table.items():
            for x in xs:
                for y in ys:
                    after[px^x,py^y,n+(x&y)] += ways
        table = after
    return table


@cache
def conditional_cost(first,second,free_parity,partner_parity,marked):
    left,right = half_bank(first,marked),half_bank(second,-1)
    totals = [0,0]
    for (lx,ly,a),v in left.items():
        for (rx,ry,b),w in right.items():
            if lx^rx==free_parity and ly^ry==partner_parity:
                totals[0] += v*w*min(a,b)
                totals[1] += v*w
    return Fraction(*totals)


def increment(first,second,px,py):
    return conditional_cost(first,second,px,py,1)-conditional_cost(first,second,px,py,0)


@cache
def ordinary_increment(px,py):
    return increment((-1,)*15,(-1,)*15,px,py)


@cache
def mixed_increment(marked_partner,active_same,active_other,px):
    first = (marked_partner,)+(1,)*active_same+(0,)*(14-active_same)
    second = (1,)*active_other+(0,)*(15-active_other)
    return increment(first,second,px,(marked_partner+active_same+active_other)%2)


def certificate():
    ordinary = {(x,y):ordinary_increment(x,y) for x,y in product(range(2),repeat=2)}
    mixed = {(b,i,j,x):mixed_increment(b,i,j,x) for b,i,j,x in product(range(2),range(15),range(16),range(2))}
    bound = 3*min(ordinary.values())+2*min(mixed.values())
    assert min(ordinary,key=ordinary.get)==(0,1)
    assert min(ordinary.values())==Fraction(4112541527449127,2**54)
    assert min(mixed.values())==Fraction(-5014575,2**26)
    assert bound==Fraction(9645445128804981,2**54)>Fraction(1,2)
    print("ordinary exact slopes",ordinary,"mixed minimum",min(mixed.values()),
          "locations",[k for k,v in mixed.items() if v==min(mixed.values())],
          "uniform combined slope per repetition",bound,float(bound),flush=True)
    return bound


if __name__=="__main__":
    certificate()
