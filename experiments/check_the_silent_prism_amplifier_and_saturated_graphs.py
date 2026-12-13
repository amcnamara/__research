"""Directed rational intervals for the amplifier. No unrolling the huge powered graphs."""
from fractions import Fraction as Q
from functools import lru_cache

import networkx as nx

from charging_a_uniform_independent_set_count_to_one_silent_prism_rotation import (
    BIAS,append_copies,high,odds_tree,orientation,partition,radius)
from check_native_outdegree_two_prism_contraction import emitted
from independent_sets_on_paired_rotation_contacts import assignments


def counts(tree):
    assert nx.is_tree(tree) and tree.out_degree(0)==0
    mass = {}
    for u in nx.topological_sort(tree):
        a,b = 1,1
        for x in tree.predecessors(u):
            i,j = mass[x]
            a *= i+j
            b *= i
        mass[u] = a,b
    return mass[0]


def response(p):
    odds = BIAS*(1-p)**20
    return odds/(1+odds)


def bounds():
    assert response(Q(1,10))==Q(1,10)
    assert 20*BIAS*Q(179,200)**19/(1+BIAS*Q(181,200)**20)**2>Q(3,2)
    left,right = Q(19,200),Q(21,200)
    for _ in range(6):
        a,b = response(right),response(left)
        nxt,moved = Q(-(-a*10**6//1),10**6),Q(b*10**6//1,10**6)
        assert nxt<left and moved>right
        left,right = nxt,moved
    assert left<Q(1,200) and right>Q(2,5)
    print("six monotone bounds",left,right,"center field nodes",len(odds_tree(BIAS)))
    for d in range(1,81):
        for n in range(1,d+1):
            t = odds_tree(Q(n,d))
            a,b = counts(t)
            assert b*d==a*n
    tree = odds_tree(BIAS)
    a,b = counts(tree)
    assert Q(b,a)==BIAS
    # A literal asymmetric one-child tree into a real 20-copy field.
    start = odds_tree(Q(1,7))
    append_copies(start,0,odds_tree(Q(1,3)),0,1)
    x,y = counts(start)
    append_copies(tree,0,start,0,20)
    a,b = counts(tree)
    assert Q(b,b+a)==response(Q(y,x+y))
    t,m,_ = emitted(tree,next(iter(tree.edges())))
    assert len(m.graph)==len(tree)
    print("explicit one-layer conflict graph",len(tree),"cells",len(m.cells))


@lru_cache(None)
def sample_signal(p,q,depth,j,d):
    # A rigorous interval for the many copies. Linear-sized exponent j is used
    # only for the first star. The last power is bounded by elementary inequalities.
    x = (1-p)/(9*(1-q)+1-p)
    grid = 1<<120
    floor = lambda y: Q(y*grid//1,grid)
    ceil = lambda y: -floor(-y)
    lo,hi = floor(x),ceil(x)
    for _ in range(depth):
        lo,hi = floor(response(hi)),ceil(response(lo))
    if lo>=Q(2,5):
        # The first star has activity at most (3/5)^(2j); K copies inhibit
        # either endpoint with probability at most K times that value.
        err = (1<<j)*(1-lo)**(2*j)
        if d is not None:
            # Occupancy of the added parent is at least (1-err)/(2-err).
            return 1/(1+2*(1/(2-err))**d),high(d)
        return Q(1,3),1/(3-2*err)
    if hi<=Q(1,200):
        pressure = (1<<j)*(1-hi)**(2*j)/2
        if d is not None:
            return Q(1,3),1/(1+2*(1-1/(2+pressure))**d)
        return 1-2/(1+pressure),Q(1)
    return Q(0),Q(1)


def audit():
    turns = [0,0,0]
    sizes = []
    @lru_cache(None)
    def probability(vertices,edges,v):
        graph = nx.Graph()
        graph.add_nodes_from(vertices)
        graph.add_edges_from(edges)
        words = list(assignments(graph))
        return Q(sum(v in s for s in words),len(words))

    def test(probe,mode):
        p = probability(tuple(probe.graph),tuple(probe.graph.edges()),probe.root)
        q,slack,h = probe.pivot,probe.slack,probe.margin
        d = probe.other
        a,b = sample_signal(p,q,probe.depth,probe.batch,d)
        sizes.append(probe.size())
        threshold = Q(2,3)
        budget = radius(d)-h+h/8  # worst returned TV plus thermal allowance
        if d is not None:
            a,b = 1-b,1-a
            threshold = 1-(high(d)+Q(1,3))/2
        if p<=q-slack:
            assert b+budget<=threshold-h/2
            turns[0] += 1
            return False
        if p>=q+slack:
            assert a-budget>=threshold+h/2
            turns[1] += 1
            return True
        turns[2] += 1
        return mode

    for g in [nx.complete_graph(5),nx.complete_bipartite_graph(3,6),
              nx.complete_bipartite_graph(2,9),nx.cycle_graph(7),nx.star_graph(8),
              nx.octahedral_graph()]:
        expected = sum(1 for _ in assignments(g))
        for d,h in [(None,Q(1,12)),(None,Q(1,500)),(4,Q(1,36)),(1,Q(1,500))]:
            for mode in (False,True):
                estimate = partition(orientation(g),Q(1,32),h,lambda pr:test(pr,mode),d)
                assert abs(estimate-expected)<=Q(expected,32)
        print("order, edges, independent sets",len(g),g.size(),expected)
    assert min(turns)>0
    print("low, high, undecided, largest compressed graph size",turns,max(sizes),flush=True)


if __name__=="__main__":
    assert radius(3)==Q(7,30)<Q(1,4)<Q(5,18)==radius(4)
    bounds()
    audit()
