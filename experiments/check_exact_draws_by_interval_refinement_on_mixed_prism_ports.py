"""Exhaust weighted conditionals, unmerged incidences, nested tapes and a thermal collision."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from exact_draws_by_interval_refinement_on_mixed_prism_ports import ExactPairs, Work, interval, decide
from mixed_signed_prism_block_ratios import ALIGNED, OPPOSITE, condition, ratio


def incidence_list(n,edges):
    neighbors = defaultdict(list)
    for i,j,(a,b,c,d) in edges:
        assert i != j
        neighbors[i].append((j,tuple(map(F,(a,b,c,d)))))
        neighbors[j].append((i,tuple(map(F,(a,c,b,d)))))
    return neighbors


def check_intervals():
    rng = Random(19226)
    empty = tests = levels = repeat = dyadic = samples = 0
    trace = Work()
    # Two orientations of a genuine asymmetric table, both signs on repeated
    # endpoints, loops and zeros, and a table entering the cone only on fusion.
    for variant in range(6):
        edges = [(0,1,(6,3,2,1)), (2,1,(9,2,4,2)), (2,3,OPPOSITE),
                 (3,0,ALIGNED), (0,2,(7,3,2,0))]
        if variant == 1:
            edges.extend([(0,1,OPPOSITE),(1,0,ALIGNED)])
        elif variant == 2:
            edges.extend([(2,2,ALIGNED),(1,1,OPPOSITE)])
        elif variant == 3:
            edges.append((1,3,(8,4,1,1)))
        elif variant == 4:
            edges = [(1,0,(1,1,1,0)),(0,1,ALIGNED)]
        elif variant == 5:
            edges = [(1,3,(8,1,4,0)),(2,1,ALIGNED)]
        weights = {i:(5,i+2) for i in range(4)}
        if variant == 5:
            weights[0] = (2,0)
        mass = {x:prod(weights[j][x[j]] for j in weights)
                *prod(t[2*x[i]+x[j]] for i,j,t in edges) for x in product((0,1),repeat=4)}
        for pattern in product((None,0,1),repeat=4):
            pins = {i:b for i,b in enumerate(pattern) if b is not None}
            cells = {x:w for x,w in mass.items() if w and all(x[i] == b for i,b in pins.items())}
            law = ExactPairs(weights,edges,pins)
            if not cells:
                assert not law.scale
                try:
                    law.draw_exact(rng)
                except ValueError:
                    empty += 1
                    continue
                raise AssertionError("impossible conditioning accepted")
            off = tuple(pins.get(i,0) for i in range(4))
            assert mass[off] == law.scale
            for root in law.active:
                z,o = (sum(w for x,w in cells.items() if x[root]==b) for b in (0,1))
                r = F(o,z)
                assert r <= 1
                p = F(o,z+o)
                tests += 1
                for L in (0,1,2,3,5,9):
                    lo,hi = interval(root,law.active,law.neighbors,L,trace)
                    assert 0 <= lo <= r <= hi <= 1 and hi-lo <= F(100,201)**L
                    assert abs(ratio(root,law.active,law.pairs,2*L)-r) <= F(1,2**L)
                    places = 2*L+12
                    scale = 1 << places
                    for a in (max(0,int(scale*p)-1),int(scale*p),min(scale-1,int(scale*p)+1)):
                        value = decide(a,places,lo,hi)
                        if value is not None:
                            assert (a+1 <= scale*p) if value else (a >= scale*p)
                        dyadic += 1
                    levels += 1
                if variant == 1 and 0 not in pins and 1 not in pins:
                    full = incidence_list(4,edges)
                    for ordering in (full,{v:list(reversed(full[v])) for v in range(4)}):
                        low,high = interval(root,law.active,ordering,12,trace)
                        assert low <= r <= high and high-low <= F(100,201)**12
                        repeat += 1
            for _ in range(2):
                chosen = law.draw_exact(rng,trace)
                residual = law.active.copy()
                direct = law.scale
                for v in law.active:
                    direct *= condition(v,chosen[v],residual,law.pairs)
                assert cells[tuple(chosen[i] for i in range(4))] == direct
                samples += 1

    print("empty, conditional ratios, certified intervals, repeated orderings, tape cells, draws",
          empty,tests,levels,repeat,dyadic,samples,trace)


def thresholds():
    maxima = []
    for d in range(1,65):
        B = max(1,(d-1).bit_length())
        U = max(F(2,3)**d*F(3,4)**j*F(d+2*j,6) for j in range(d+1))
        assert U*F(201,100)**B <= F(999,1000)
        maxima.append(U*2**B)
    print("first six charged slopes",maxima[:6])
    for n in range(2,7):
        mass = Counter()
        # Explicit proposal, two independent ground calls and accepted hot weight.
        q = F(1,2**(n+1))
        levels = [None if x%5 == 4 else x%3 for x in range(1<<n)]
        gs = [i for i,e in enumerate(levels) if e==0]
        g = len(gs)
        for x,e in enumerate(levels):
            if e == 0:
                mass[x] += F(1,g)
            elif e:
                for l,r in product(gs,repeat=2):
                    if l == r:
                        mass[x] += q**e/g**2
        assert {x:w*g for x,w in mass.items()} == {x:q**e for x,e in enumerate(levels) if e is not None}


class ForcedTail:
    """One possible finite tape. The two independent ground calls happen to agree."""

    def __init__(self,N,q,candidate):
        self.N,self.q,self.x = N,q,candidate
        self.calls = 0

    def randrange(self,n):
        self.calls += 1
        if self.calls == 1:
            assert n == self.q.denominator + (self.q.numerator << self.N)
            return self.q.denominator
        return 0

    def getrandbits(self,k):
        self.calls += 1
        if self.calls == 2:
            assert k == self.N
            return self.x
        return 0


def persistent_prefix():
    # The one-edge conditional is 1/4. Prefix 00... from just below the
    # threshold forces several refinements when it is not yet enclosed.
    law = ExactPairs({0:(1,1),1:(1,1)},[(0,1,OPPOSITE)])
    class Stream:
        def __init__(self,k):
            self.i,self.x = k, (1 << (k-2))-1
        def getrandbits(self,j):
            self.i -= j
            return (self.x >> self.i) & ((1 << j)-1) if self.i >= 0 else 0
    work = Work()
    draw = law.draw_exact(Stream(20),work)
    assert draw == {0:1,1:0} and work.refinements >= 1
    print("fixed-prefix refined",draw,work)
    # At a center with one positively and one negatively oriented incident
    # table, pin the first leaf to 1 and the second to 0 or vice versa.
    prices = []
    for a,b in ((1,0),(0,1)):
        prices.append([OPPOSITE[2*i+a]*OPPOSITE[2*(1-i)+b] for i in (0,1)])
    assert prices == [[1,0],[0,1]]
    print("mixed polarity reversal", prices)


if __name__ == "__main__":
    thresholds()
    persistent_prefix()
    check_intervals()
