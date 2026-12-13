"""Paired YES and NO tests from unmarked edges, including a topology permutation."""

from collections import Counter
from itertools import product, permutations
from math import prod
from random import Random
import networkx as nx

from deciding_the_coupled_marker_on_recognized_cubic_reductions import (
    all_colorings, decide, Outside)
from matching_tips_across_different_coupled_cubic_ring_orders import corrected,scrambled
from recovering_a_coupled_flow_through_petersen_six_terminals import (
    COLORS,INSIDE,Transfer,edge,hull,internal,sites,valid)
from simultaneous_six_cycle_corrections_for_the_coupled_prism_marker import pentagons


def check_ports():
    counts = Counter()
    for a,b,c,d,e,f in product(COLORS,repeat=6):
        word = list(internal(a,b,c,d,e,f))
        t = a^b^c
        assert len(word)==int(bool(t) and t==d^e^f and (a==t)!=(d==t))
        for w in word:
            slots = {1:[a,d],3:[e],4:[b],5:[c],6:[],7:[f],8:[],9:[]}
            for (u,v),h in zip(INSIDE,w,strict=True):
                slots[u].append(h)
                slots[v].append(h)
            assert all(sorted(s)==[1,2,3] for s in slots.values())
        counts[len(word)]+=1
    assert counts=={1:72,0:657}
    for order in permutations(COLORS):
        possibilities = list(sites(order))
        hist = Counter(p for p,q,r in possibilities)
        for mask in product((False,True),repeat=3):
            assert hist[mask]==(2,2,0,3)[sum(mask)]
        for _,central,(r,s,t) in possibilities:
            assert tuple(x^y for x,y in zip((r^s,r^t,s^t),central))==order
    print("extensions",dict(counts),"center degrees",dict(Counter(sum(a) for a,b,c in possibilities)))


def multiplier(g):
    return sum(prod((2,2,0,3)[d[x]] for x in g)
               for tails in product(*list(g.edges)) for d in (Counter(tails),))


def mixed(s,no):
    left = scrambled(s)
    right = nx.petersen_graph() if no else nx.cycle_graph(10)
    if not no:
        right.add_edges_from((i,i+5) for i in range(5))
    g = nx.disjoint_union(left,right)
    a,b = next(iter(left.edges))
    x,y = len(left),len(left)+1
    g.remove_edges_from(((a,b),(x,y)))
    g.add_edges_from(((a,x),(b,y)))
    return g


def scrub(g,seed):
    order = list(g)
    Random(seed).shuffle(order)
    return nx.relabel_nodes(g,dict(zip(g,order)))


def main():
    check_ports()
    for b in (nx.complete_graph(4),nx.complete_bipartite_graph(3,3),
              nx.petersen_graph(),nx.circular_ladder_graph(4)):
        x = Transfer(scrub(hull(b),73))
        z = multiplier(x.base)
        assert z
        c = list(all_colorings(x.base))
        for w in c:
            assert x.contract(x.lift(w))==w
        print("v, old, orientation factor, predicted total",len(b),len(c),z,z*len(c))
    assert len(list(all_colorings(nx.petersen_graph())))==0
    assert len(list(all_colorings(mixed10())))==36
    for s in (4,8,12,16):
        for no in (False,True):
            p = mixed(s,no)
            g = scrub(hull(p),90313+11*s)
            assert len(g)==13*len(p)
            assert sum(1 for _ in pentagons(g))==2*p.number_of_edges()
            assert corrected(g) is None
            reverse = Transfer(g)
            assert len(reverse.base)==len(p)
            w = decide(g)
            assert (w is None)==no
            if not no:
                assert valid(g,w)
                assert valid(reverse.base,reverse.contract(w))
            print("s, old, recovered input, colorable",s,len(p),len(g),w is not None,flush=True)
    # A large unrecognized graph must not be reported uncolorable.
    try:
        decide(nx.circular_ladder_graph(12))
    except Outside:
        pass
    else:
        raise AssertionError("incorrect scope")
    b = nx.complete_graph(4)
    twice = scrub(hull(hull(b)),13)
    assert valid(twice,decide(twice))


def mixed10():
    g = nx.cycle_graph(10)
    g.add_edges_from((i,i+5) for i in range(5))
    return g


if __name__=="__main__":
    main()
