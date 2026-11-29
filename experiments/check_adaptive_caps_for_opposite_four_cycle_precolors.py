"""Check the four-ray quotient, two wire pins, and connected multi-copy amplification."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

import networkx as nx

from adaptive_caps_for_opposite_four_cycle_precolors import (
    RAYS, RayClosure, closing_count, connected_product, cube_strip, first_pair_counts,
    ray_coefficients, tolerance)
from check_four_cycle_precolorings_with_constant_permission_pins import vertex_extensions
from check_one_unpinned_count_for_a_four_cycle_precoloring import (
    PRECOLORS, contract, precision_pair, profile)
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from regular_completions_on_half_clique_permissions import color_from_half_set, half_set_from_color


def check_cone():
    stats = Counter()
    for n in (0,1,2,5,19,43):
        k = 1<<n
        p,q = first_pair_counts(n)
        low,high = Fraction(4*k+1,4*k+6),Fraction(4*k+3,4*k-2)
        observed = []
        for a,b,c in product(range(12),repeat=3):
            d = a+c-b
            if d<0:
                continue
            cap = a,b,c,d
            w = ray_coefficients(cap)
            assert min(w.values())>=0
            assert tuple(sum(w[r]*RAYS[r][i] for r in RAYS) for i in range(4))==cap
            a0,a1 = closing_count(p,cap),closing_count(q,cap)
            assert tolerance(a0,a1)<=Fraction(5,8*k+1)
            stats["cap comparisons"] += 1
            if a0:
                observed.append(Fraction(a1,a0))
                answer = Fraction(2*a0*a1,a0+a1)
                assert all(abs(answer-z)<=Fraction(5,8*k+1)*z for z in (a0,a1))
                stats["common rational answers"] += 1
            else:
                assert a1==0
        assert (min(observed),max(observed))==(low,high)
        # An estimator calibrated to 0 and 1 must cancel at the negative input.
        coefficient = 1/(high-low)
        t = [(coefficient/closing_count(p,RAYS["AD"]),"AD"),
             (-coefficient/closing_count(p,RAYS["BC"]),"BC")]
        assert [sum(c*closing_count(v,RAYS[r]) for c,r in t) for v in (p,q)]==[0,1]
        assert sum(abs(c)*closing_count(p,RAYS[r]) for c,r in t)==2/(high-low)
        for m in (1,2,5,17,60):
            expected = (high**m-1)/(high**m+1)
            assert tolerance(closing_count(p,RAYS["AD"])**m,closing_count(q,RAYS["AD"])**m)==expected
            stats["multi-copy thresholds"] += 1
    print("four-ray relative envelopes",dict(stats))


def one_word(cap):
    # Choose a named B, C or D precolor whose two wire values avoid forbidden colors.
    for colors in PRECOLORS[1:]:
        chosen = next(vertex_extensions(cap.source,colors),None)
        if chosen:
            try:
                return cap.coloring(chosen)
            except ValueError:
                pass
    raise AssertionError("all paired orbits should be available")


def native(cap,word):
    factor,half = half_set_from_color(cap.graph,word)
    assert color_from_half_set(cap.graph,factor,half)==word
    print_word,rows,loss = packed_native_word(len(cap.graph),half,factor)
    assert loss==0
    return print_word.sites,rows


def direct_counts():
    seeds = precision_pair(0)
    stats = Counter()
    for n in (0,1,2,4,8):
        k = 1<<n
        for yes,(seed,p) in enumerate(zip(seeds,first_pair_counts(n),strict=True)):
            src = cube_strip(seed,n)
            assert len(src.triangles)==16+6*n and len(src.vertices)==11+3*n
            assert len(set(map(frozenset,src.edges)))==len(src.edges)
            if n<=2:
                assert profile(src)==p
                stats["enumerated primal profiles"] += 1
            for ray,vector in RAYS.items():
                c = RayClosure(src,ray)
                assert nx.check_planarity(c.graph)[0]
                total,_ = contract(c.graph)
                assert total==c.factor*closing_count(p,vector)
                assert contract(c.graph,[next(iter(c.expansion.reference))])[0]*3==2*total
                stats["physical contractions"] += 2
                if n<=1:
                    word = one_word(c)
                    bits,rows = native(c,word)
                    stats["full native bits"] += bits
                    stats["perfect native rows"] += rows
            for marks in ((),(0,),(1,),(0,1)):
                c = RayClosure(src,"AB",marks)
                assert c.pins<=c.expansion.reference and len({v for e in c.pins for v in e})==2*len(marks)
                count,_ = contract(c.graph,c.pins)
                expected = [48,32,16+8*yes][len(marks)]*k
                assert count==c.factor*expected
                stats["physical contractions"] += 1
                if n==2:
                    word = one_word(c)
                    assert all(word[e]<2 for e in c.pins)
                    bits,rows = native(c,word)
                    stats["full native bits"] += bits
                    stats["perfect native rows"] += rows
        print("actual four-ray ratio extrema",n,Fraction(4*k+1,4*k+6),Fraction(4*k+3,4*k-2))
    print("single-copy literal checks",dict(stats))


def networks():
    n = 1
    sources = [cube_strip(s,n) for s in precision_pair(0)]
    p = first_pair_counts(n)
    threshold = Fraction(5,1+8*(1<<n))
    nodes = rows = mixed = 0
    caps = {}
    for yes,src in enumerate(sources):
        for ray in ("AB","AD"):
            cap = RayClosure(src,ray)
            caps[yes,ray] = cap,one_word(cap)
    for order in (("AD","AD"),("AD","AB"),("AD","AD","AD")):
        totals = {}
        for labels in product(range(2),repeat=len(order)):
            choices = [caps[i,r] for i,r in zip(labels,order,strict=True)]
            final,color = connected_product(*zip(*choices,strict=True))
            assert nx.check_planarity(final.graph)[0]
            observed,_ = contract(final.graph)
            components = [4*closing_count(p[i],RAYS[r]) for i,r in zip(labels,order,strict=True)]
            assert observed==Fraction(prod(components),6**(len(order)-1))
            assert all({color[tuple(sorted((v,w)))] for w in final.graph[v]}=={0,1,2} for v in final.graph)
            totals[labels] = observed
            nodes += len(final.graph)
            if order==("AD","AB") and labels==(0,1):
                _,rows = native(final,color)
        for labels,t in totals.items():
            for i in range(len(order)):
                neighbor = labels[:i]+(1-labels[i],)+labels[i+1:]
                assert tolerance(t,totals[neighbor])<=threshold
                mixed += 1
        if set(order)=={"AD"}:
            assert Fraction(totals[(1,)*len(order)],totals[(0,)*len(order)])==Fraction(11,6)**len(order)
    print("connected three-edge sums",nodes,"literal vertices",mixed,"one-copy replacements",rows,"perfect rows")


if __name__=="__main__":
    check_cone()
    direct_counts()
    networks()
