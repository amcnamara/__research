"""Exhaust small cut parities and score both native words after hidden concentrated parity noise."""

from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE,balanced_fallback,log_bounds
from interpolating_a_basis_of_the_original_pivot_parities import odd_target
from reading_two_edge_cuts_for_a_near_odd_pivot_word import construct,construct_printed,two_edge_cuts


def all_cuts():
    graphs = cuts = pairs = 0
    for n in range(3,6):
        possible = list(combinations(range(n),2))
        for bits in range(1<<len(possible)):
            edges = [e for i,e in enumerate(possible) if (bits>>i)&1]
            graph = nx.Graph()
            graph.add_nodes_from(range(n))
            graph.add_edges_from(edges)
            if not nx.is_connected(graph) or any(nx.bridges(graph)):
                continue
            actual = {cut:frozenset(side) for cut,side in two_edge_cuts(edges)}
            assert len(actual)==sum(1 for _ in two_edge_cuts(edges))
            for a,b in combinations(range(len(edges)),2):
                graph.remove_edges_from((edges[a],edges[b]))
                side = frozenset(nx.node_connected_component(graph,edges[a][0]))
                assert (len(side)<n)==((a,b) in actual)
                if len(side)<n:
                    assert actual[a,b]==side
                graph.add_edges_from((edges[a],edges[b]))
                pairs += 1
            graphs += 1
            cuts += len(actual)
    return graphs,pairs,cuts


def signed_chain(degree,seed):
    rng = Random(seed)
    base = list(balanced_fallback(degree))
    width = max(abs(v) for row in base for v in row)
    blocks = [[[(1 if v>0 else -1)*(abs(v)+i*width) for v in row] for row in base] for i in range(8)]
    for i in range(7):
        pos = 2*(i%2)
        a,b = blocks[i][pos],blocks[i+1][pos]
        a[1],b[1] = b[1],a[1]
    rows = [r for block in blocks for r in block]
    assert all(odd_target(r)==0 for r in rows)
    positions = defaultdict(lambda:([],[]))
    for i,(p,_,v) in enumerate(blocks[0]):
        if p<0:
            positions[abs(v)][v<0].append(i)
    pairs = []
    for plus,minus in positions.values():
        assert len(plus)==len(minus)==degree//2
        rng.shuffle(minus)
        pairs.extend(zip(plus,minus))
    for a,b in pairs:
        if rng.randrange(3)==0:
            for j in (a,b):
                rows[j][2] *= -1
    assert len(pairs)*32==len(rows)
    signed = Counter(v for r in rows for v in r[1:])
    assert all(signed[v]==signed[-v]==degree//2 for v in signed)
    even = [r for r in rows if odd_target(r)]
    assert all(r[0]<0 for r in even) and literal_score(rows,{abs(v):0 for r in rows for v in r})==0
    return tuple(map(tuple,rows)),pairs,len(even)


def residual_packing(rows,pairs):
    columns = defaultdict(int)
    desired = 0
    for i,row in enumerate(rows):
        for v in row:
            columns[abs(v)] |= 1<<i
        desired |= odd_target(row)<<i
    basis = {}
    def reduce_word(x):
        # Canonical remainder has zero in every pivot position.
        for i in sorted(basis,reverse=True):
            if (x>>i)&1:
                x ^= basis[i]
        return x
    def add(x):
        while x:
            i = x.bit_length()-1
            if i not in basis:
                basis[i] = x
                return True
            x ^= basis[i]
        return False
    for x in columns.values():
        add(x)
    syndrome = reduce_word(desired)
    singles = {reduce_word(1<<i) for i in range(len(rows))}
    assert syndrome and syndrome not in singles and not any((syndrome^u) in singles for u in singles)
    rank = sum(add((1<<a)|(1<<b)) for a,b in pairs)
    return rank,len(singles)


def block_word():
    rng = Random(32571320)
    rows,pairs,exceptions = signed_chain(16,629)
    rank,syndromes = residual_packing(rows,pairs)
    assert rank>0
    answer = construct(rows)
    assert answer is not None
    raw,erased,loss = answer
    assert erased and literal_score(rows,raw)==loss<=len(rows)//16
    scores = []
    total = 0
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        printed,_ = transformed([r for block in blocks for r in block],rng)
        full,n,missed = construct_printed(printed)
        assert n and literal_score(printed,full)==missed<=len(rows)//16
        assert set(full)=={abs(v) for r in printed for v in r}
        scores.append(missed)
        total += len(printed)
    return len(rows),len(pairs),exceptions,rank,syndromes,loss,scores,total


def asymptotic():
    noisy_fraction = F(1,2**48)
    lower_radius = F(1,2**59)
    assert F(1,32)-F(2,DEGREE)>F(1,33)
    # H(x) <= x(1-log x); e.g. integrate 1/(1-x) on [0,x].
    entropy = lower_radius*(1+59*log_bounds(F(2))[1])
    assert noisy_fraction/33-entropy>20*lower_radius
    assert 4*2*noisy_fraction/32==F(1,2**50)
    return float(noisy_fraction/33-entropy),float(lower_radius)


if __name__=="__main__":
    print("Bridgeless graphs, edge pairs and exact disconnecting cuts",all_cuts())
    print("Old rows, toggle pairs, inactive exceptions, quotient rank and distinct single syndromes,"
          " canonical/bare/decorated losses, printed rows",block_word())
    print("Certified exponential coefficient and parity-distance fraction",asymptotic())
