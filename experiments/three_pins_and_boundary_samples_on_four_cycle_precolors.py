"""Projected three-pin cap cone and the twice-extended quadrilateral family."""

from fractions import Fraction

from adaptive_caps_for_opposite_four_cycle_precolors import cube_strip, turn


PIN_RAYS = {"B":(0,1,0,0), "C":(0,0,1,0), "D":(0,0,0,1),
            "AB":(1,1,0,0), "AD":(1,0,0,1)}


def pin_coefficients(profile):
    """Here entries count all named exterior colorings in a boundary orbit."""
    a,b,c,d = profile
    if min(profile)<0 or a>b+d:
        raise ValueError("outside the three-pin projected cap cone")
    mixed = min(a,b)
    return {"AB":mixed, "AD":a-mixed, "B":b-mixed, "C":c, "D":d-a+mixed}


def second_disk(seed,n):
    return cube_strip(turn(cube_strip(seed,n)),n)


def second_pair_counts(n):
    k = 1<<n
    negative = (0, 8*k**3-4*k*k, 4*k**4+10*k**3-2*k*k, 4*k**4+2*k**3+2*k*k)
    positive = (8*k*k, 8*k**3+2*k*k, 4*k**4+5*k**3-3*k*k, 4*k**4-3*k**3+3*k*k)
    return negative,positive


def total(source,cap):
    return sum(x*y for x,y in zip(source,cap,strict=True))


def exterior_tv(first,second,cap):
    """Full exterior state TV distance, using exchangeability within each orbit."""
    x,y = total(first,cap),total(second,cap)
    if not x and not y:
        return Fraction()
    if not x or not y:
        return Fraction(1)
    return sum(c*abs(Fraction(a,x)-Fraction(b,y)) for a,b,c in zip(first,second,cap,strict=True))/2
