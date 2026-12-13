"""Enumerate true and rounded laws independently on mixed pair multigraphs. No clause parser."""

from fractions import Fraction as F
from itertools import combinations,product
from math import comb,prod
from random import Random

from mixed_signed_prism_block_ratios import (
    ALIGNED, OPPOSITE, ProjectedPairLaw, condition, ratio, ratio_budget,
)


def total(bitword,weights,edges,pins):
    if any(bitword[i]!=b for i,b in pins.items()):
        return 0
    return (prod(w[bitword[i]] for i,w in weights.items())
            *prod(t[2*bitword[i]+bitword[j]] for i,j,t in edges))


def rounded_law(model,epsilon):
    """Test the actual draw at each leaf against its fair-tape product probability."""
    law = {}
    levels = ratio_budget(len(model.active),epsilon/2)
    tape = 1 << (levels//2)
    def visit(active,word,mass,coins):
        if not active:
            sequence = iter(coins)
            class Fixed:
                def getrandbits(self,n):
                    assert 2**n == tape
                    return next(sequence)
            assert model.draw(Fixed(),epsilon) == word
            law[tuple(word[i] for i in range(len(word)))] = mass
            return
        v = next(iter(active))
        r = ratio(v,active,model.pairs,levels)
        k = tape*r.numerator//(r.numerator+r.denominator)
        for bit,count,coin in ((0,tape-k,k),(1,k,0)):
            if count:
                child = active.copy()
                scale = condition(v,bit,child,model.pairs)
                assert scale>0
                visit(child,word|{v:bit},mass*count/tape,coins+[coin])
    visit(model.active,model.pins,F(1),[])
    assert sum(law.values()) == 1
    return law


def small():
    epsilon = F(1,8)
    cases = zeros = leaves = truncations = 0
    worst = F(0)
    worst_log_proxy = F(0)
    for signs in product((ALIGNED,OPPOSITE),repeat=3):
        for polarity in (0,1):
            weights = {0:(1,1),1:(3,2),2:(4,3),3:(2,2),4:(5,2)}
            edges = list(zip((0,1,2),(1,2,0),signs))
            edges.extend([(1,0,(10,3,5,2)),(3,3,signs[2]),(2,3,(8,4,2,polarity))])
            for requested in product((0,1,None),repeat=2):
                pins = {i:b for i,b in enumerate(requested) if b is not None}
                model = ProjectedPairLaw(weights,edges,pins)
                law = {bits:total(bits,weights,edges,pins) for bits in product((0,1),repeat=5)}
                z = sum(law.values())
                estimate = model.partition(epsilon)
                assert abs(estimate-z) <= z*epsilon
                if not z:
                    zeros += 1
                    try:
                        model.draw(Random(),epsilon)
                    except ValueError:
                        continue
                    raise AssertionError("accepted empty support")
                actual = rounded_law(model,epsilon)
                leaves += len(actual)
                assert all(law[k]>0 for k in actual)
                tv = sum(abs(actual.get(k,0)-F(w,z)) for k,w in law.items())/2
                assert tv <= epsilon
                worst = max(worst,tv)
                worst_log_proxy = max(worst_log_proxy,abs(estimate/z-1))
                for v in model.active:
                    z1 = sum(w for b,w in law.items() if b[v])
                    exact = F(z1,z-z1)
                    for levels in range(0,10):
                        r = ratio(v,model.active,model.pairs,levels)
                        assert (r-exact)**2*2**levels <= 1
                        truncations += int(r!=exact)
                    assert ratio(v,model.active,model.pairs,64)==exact
                cases += 1
    print("five vertices: nonempty, zero, rounded leaves, inexact messages, worst TV, relative error",
          cases,zeros,leaves,truncations,worst,worst_log_proxy)
    for weights,edges in (({0:(2,3)},[]),({0:(1,1),1:(1,1)},[(0,1,(1,2,1,0))])):
        try:
            ProjectedPairLaw(weights,edges)
        except ValueError:
            continue
        raise AssertionError("unpriced activity or reversed table accepted")


def mixed_cliques():
    # Two internally aligned cliques and every cross edge opposite, so only one side
    # may have occupied vertices. All 00 pairs cost a multiplicity of two.
    epsilon = F(1,16)
    for half in (3,5,8,16,32):
        n = 2*half
        weights = {v:(1,1) for v in range(2*n)}
        edges = [(i,j, OPPOSITE if i<half<=j else ALIGNED)
                 for i,j in combinations(range(n),2)]
        # A private opposite edge contributes 3 or 1. The largest atom is the
        # all-vacant assignment, with probability at most (2/3)^n.
        edges.extend((i,i+n,OPPOSITE) for i in range(n))
        z = (2**comb(n,2)*3**n+
             sum(2*comb(half,k)*2**comb(n-k,2)*3**(n-k) for k in range(1,half+1)))
        stats = [0]
        model = ProjectedPairLaw(weights,edges)
        estimate = model.partition(epsilon,stats)
        word = model.draw(Random(781+n),epsilon,stats)
        assert total(word,weights,edges,{}) > 0
        assert abs(estimate-z)*16 <= z
        print("mixed clique core n, signed edges, messages count+draw, relative error, occupied",
              n,len(edges),stats[0],float(abs(estimate/z-1)),sum(word.values()))


if __name__ == "__main__":
    small()
    mixed_cliques()
