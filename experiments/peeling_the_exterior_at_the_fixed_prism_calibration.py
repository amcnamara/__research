"""A degree certificate for the prescribed path j=n. No count oracle.

Use the normalized free and blocked tree messages below only in the
proof. At run time the receiver needs the number of exterior edges.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

import networkx as nx

from calibrated_seven_layer_prism_weights import (
    NamedParityFiber, NumberedCyclicSAT, ParityReference, branch,
    calibration_estimate, classify, coin, front_estimate, mixture,
)

T, G, P = F(178667,100000), F(1045157,1000000), F(1618033,1000000)
HULL = tuple((F(x,100000),F(y,100000)) for x,y in (
    (111941,55971),(111738,60160),(101901,97491),(101454,98379),
))


def dominated(x,y):
    # A coordinatewise upper bound on the segment with first coordinate
    # at least x. The list runs from the rightmost to the highest point.
    for (a,b),(c,d) in zip(HULL,HULL[1:]):
        assert a>c and d>b
        if a>=x:
            t = max(0,(x-c)/(a-c))
            if y<=t*b+(1-t)*d:
                return True
    return False


def normalized(k):
    for count in range(k+1):
        for rows in combinations_with_replacement(HULL,count):
            yield (prod((x for x,y in rows),start=F(1))/T,
                   prod((y for x,y in rows),start=F(1))/T)


def certificate():
    trees = 0
    for a,b in normalized(5):
        assert dominated(a+b,a)
        trees += 1
    core = [(r,a*G**(r-2),b*G**(r-2)) for r in range(2,7) for a,b in normalized(6-r)]
    peak = 0
    edges = 0
    for (r,a,b),(s,c,d) in combinations_with_replacement(core,2):
        value = (a+b)**s*c**r + a**s*((c+d)**r-c**r)
        assert 0<value<=1
        peak = max(value,peak)
        edges += 1
    assert peak==127*G**48/T**12
    assert T**200<G**449*P**200 and P*P<P+1
    assert (trees,len(core),edges)==(126,126,8001)
    return trees,len(core),edges,peak


def test_density(outside):
    m = len(outside)
    return (m>0 and not outside.is_directed() and not outside.is_multigraph()
            and not nx.number_of_selfloops(outside) and nx.is_connected(outside)
            and max(dict(outside.degree()).values())<=6
            and 400*outside.number_of_edges()>=849*m)


def dense_interval(shores,degree=5,height=8,*,minimum=False):
    outside,j,a,b = classify(shores,degree,height)
    n0 = 2*sum(degree**i for i in range(height+1))
    valid = test_density(outside)
    if minimum:
        valid = (len(outside)>0 and not outside.is_directed() and not outside.is_multigraph()
                 and not nx.number_of_selfloops(outside) and nx.is_connected(outside)
                 and all(2<=k<=6 for _,k in outside.degree())
                 and (min(dict(outside.degree()).values())>=3
                      or 2000*outside.number_of_edges()>=4093*len(outside)))
    if a!=b or a<=0 or j!=n0+len(outside) or not valid:
        raise ValueError("need common scalar, prescribed length and certified density")
    # B_(n0+m)/B_n0 >= phi^m / 2. This uniform shortcut avoids a
    # high-denominator rational exponent at every new graph order.
    cost = F(2*branch(degree,height,False)[0],calibration_estimate(degree,height-1,n0).low)
    if cost>=F(1,1<<20):
        # Small harness with a shorter marker.
        exact_back = calibration_estimate(degree,height-1,j)
        front = front_estimate(degree,height,(F(1),P**len(outside)))
        return mixture(front,exact_back,a,b)
    p = calibration_estimate(degree,height-1,j).p
    return max(0,p-cost),min(1,p+cost)


def from_names(model,pins,pair,degree=5,height=8,*,minimum=False):
    if (len(model.shores)!=2 or len(pair)!=2 or len(set(pair))!=2
            or not set(pair).isdisjoint(pins) or
            any(not set(pair).isdisjoint(p) for p,b in model.observed)):
        raise ValueError("need two live shores and two untouched names")
    first = NamedParityFiber(model.native,model.ref,model.observed+(((pair[0],),0),))
    if first.logical!=model.fiber.logical or 2*first.lift_count!=model.fiber.lift_count:
        raise ValueError("first name not certified fair")
    effects = model.inspect(pair,price=False)
    if len(effects)!=2 or effects[0][1]!=effects[1][1]:
        raise ValueError("need a common offset")
    shores = [(sh.graph,marks,sh.constant)
              for sh,(marks,_,_) in zip(model.shores,effects,strict=True)]
    if any(not marks for _,marks,_ in shores):
        raise ValueError("two edge markers required")
    l,h = dense_interval(shores,degree,height,minimum=minimum)
    return (1-h,1-l) if effects[0][1] else (l,h)


def dense_pair(printed,pins,observations,pair,rng,*,weight=None,degree=5,height=8,minimum=False):
    model = ParityReference(NumberedCyclicSAT(printed),pins,observations,weight=weight)
    interval = from_names(model,pins,pair,degree,height,minimum=minimum)
    sample = coin(interval,model.fiber.logical_count*model.law.q,rng)
    if sample is None:
        raise ValueError("outside the registered height or precision")
    return sample


if __name__=="__main__":
    *sizes,peak = certificate()
    print("tree vectors, core types, edge cases, maximum",*sizes,float(peak))
    b = branch(5,8,False)[0]
    back = calibration_estimate(5,7,976562).low
    assert b*(1<<21)<back and b*(1<<25000)>back
    print("front deficit in bits",back.bit_length()-b.bit_length())
