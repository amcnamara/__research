"""The service-row and floor-mass checks for the actual guarded SAT image.

Supports the two published depth-eight budgets. Uncalibrated inputs to
the scalar checks are allowed only where the inputs are explicit counts.
"""
from fractions import Fraction as F

import networkx as nx

from a_three_way_copy_in_simple_bipartite_prism_exchanges import MODES
from check_the_guarded_split_twice_at_the_numbered_prism_marker import (
    data, linear_marker, truth, verify)
from keeping_the_paths_away_from_the_prism_marker import EXP, sectors, signed, system
from packing_the_full_eighth_layer_prism_switch import wired
from pricing_the_short_tails_on_the_eighth_prism_layer import ALPHA, BETA, SHARED
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import InnerSplit

BUDGETS = ((40,1 << EXP),(35,5 << (2*SHARED)))


def first_service(d):
    """Necessary for the numbered double Split, even before reading a guard.

    Includes the folded orientation to avoid relying on an excluded sign.
    False certifies that this input is outside the family.
    """
    return (d.marker==1-int(d.inverted) and len(d.triples)>=3
            and all(a==0 and b==j and c>=3 for j,(a,b,c) in enumerate(d.triples[:3])))


def miss(n):
    # The passive flag's three modes are ordered 4, 0, 3. A corner
    # x=0,y=j is exported only if port j nominates rotation j.
    tags=tuple(next(t for t,mask in enumerate((4,0,3)) if mask>>k & 1) for k in range(3))
    assert set(MODES[2])=={4,0,3} and tags==(2,2,0)
    assert all(t!=j for j,t in enumerate(tags))
    return tuple((0,b,b) for b in range(3*(n+3),3*(n+4)))


def controls():
    h=system(nx.complete_bipartite_graph(2,5),0,[1],depth=1,arity=1,copies=0)
    for cnf,pad in [(((1,2),),0),(((1,),(-1,)),0),(((-1,-2),),1)]:
        a=linear_marker(2,cnf,pad,triads=True,pad_to=2*h.n)
        v=data(a)
        assert first_service(v)
        _,seen=verify(a,v,truth(2,cnf,pad))
        print("guard",len(v.triples),v.triples[v.marker],1,len(seen))
    for inv in (0,1):
        d=data(signed(h,bool(inv)))
        assert d.triples[:3]==miss(h.n) and not first_service(d)
        assert len(d.triples)==len(v.triples)
        try:
            InnerSplit(d.triples,d.marker,inv)
        except ValueError as e:
            assert "local endpoint" in str(e)
        else:
            raise AssertionError("impossible second split")
        print("ring",inv,len(d.triples),d.triples[d.marker])


def valuation(x):
    assert x>0
    return (x & -x).bit_length()-1


def odds():
    # These are precisely the numerical premises of GuardedPrismOdds.neither.
    (a,b),(c,d)=sectors(8,5)
    assert a<2*b and b<a and 16*d<c<18*d
    assert list(map(valuation,(a,b,c,d)))==[0,25,5,0]
    v=[]
    for k in range(1,9):
        assert valuation(a*(2*k*b-a))==0
        w=valuation(c*(c-2*k*d))
        assert w==6+valuation(k) and 6<=w<=9
        v.append(w)
    for m,K in BUDGETS:
        e=valuation(K)
        assert (m,e) in ((40,654117),(35,654112))
        assert [(e+w)%m for w in v]==[3,4,3,5,3,4,3,6]

        # For all signals on the decisive sides, keep the old calibration.
        # Compute each comparison by integer cross products.
        def bounds(u,lo,hi):
            y,x=u.denominator**m,K*u.numerator**m
            vacant=a*a*y+c*c*x
            hit=2*(a*b*y+c*d*x)
            assert lo*(vacant+hit)<10**6*hit<hi*(vacant+hit)
            return hit/(vacant+hit)
        low=bounds(ALPHA,102315,102465)
        high=bounds(BETA,602469,602533)
        assert bounds(F(0),602469,602533)>high
        assert 102315*(c+2*d)<10**6*(2*d)<102465*(c+2*d)
        # k=0..9 covers both orientations through the closest unit fractions.
        # Larger k makes the smaller probability at most 1/11.
        for k in range(10):
            for x in (F(1,1+k),F(k,1+k)):
                for l,r in ((102315,102465),(602469,602533)):
                    assert 10**6*x<l-2002 or 10**6*x>r+2002
        print("m,v2(K),residues,calibrated",m,e,[(e+w)%m for w in v],low,high)


def original():
    # Replay the real forty-copy singleton coordinates on the archived
    # bipartite signal control. No expansion of its microscopic print.
    for v in (0,2):
        sig,starts,incoming=wired(v)
        n=len(sig)
        assert n==11161806 and len(starts)==EXP and sig[3]==3
        assert tuple(incoming[:2])==(4,5)
        assert len(incoming)==(5**9-1)//2
        print("original singleton slots, first incompatible row",n,miss(n))


if __name__=="__main__":
    controls()
    odds()
    original()
