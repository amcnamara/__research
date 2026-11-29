"""Sharper computable floors on the same universal fair proposal."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from check_return_support_on_two_quaternary_cycles import CORRIDOR, signed_connection_rows
from check_root_support_on_mixed_quaternary_additions import permutation_matrix
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_uniform_root_trials_on_all_closed_quaternary_additions import digit_sum_hist
from protected_cores_in_mixed_quaternary_additions import core_size
from protected_returns_after_rigid_quaternary_contraction import (
    ContractedReturnRootLaw, contracted_floor, cotree_pair, graph_on, projected_weights, region_floor,
)
from root_support_on_mixed_quaternary_additions import DIGITS, point, quotient, suppress_regions


def sign_conditioning():
    # Two independent rigid tree orientations and two crossed links between their components.
    rng = Random(784856)
    stats = 0
    for trial in range(4):
        choices = []
        for _ in range(2):
            offset = rng.randrange(4)
            choices.append(((1,offset),(-1,(offset+2*rng.randrange(2))%4)))
        chord = {(0,2):(0,2,1,3),(1,3):(3,1,2,0)}
        integer = {e:[(x,p[x],1) for x in DIGITS] for e,p in chord.items()}
        for e,params in zip(((0,1),(2,3)),choices):
            counts = Counter()
            for (s,c),weight in zip(params,(1,3)):
                counts.update({(x,(s*x+c)%4):weight for x in DIGITS})
            integer[e] = [(x,y,w) for (x,y),w in counts.items()]
        hist,total = digit_sum_hist(4,integer)
        expected = Counter()
        for i,j in product(range(2),repeat=2):
            (s,c),(t,d) = choices[0][i],choices[1][j]
            # Keep the second endpoint of each tree as its group's additive site.
            projected = Counter()
            for x,y in product(DIGITS,repeat=2):
                u = (-s*x+y+c)%4
                v = (-t*chord[0,2][x]+chord[1,3][y]+d)%4
                projected[u,v] += 1
            for z in product(DIGITS,repeat=4):
                key = ((z[1]-s*z[0])%4,(z[3]-t*z[2])%4)
                expected[z] += F((1,3)[i]*(1,3)[j],16)*F(projected[key],4)
        for z in product(DIGITS,repeat=4):
            assert expected[z]==F(4**3*hist.get(z,0),total)
            stats += 1
    return stats


def internal_chords():
    rigid = permutation_matrix((0,3,2,1))
    cross = permutation_matrix((0,2,1,3))
    edges = {e:(cross if e in ((0,2),(1,3)) else rigid) for e in combinations(range(4),2)}
    alpha,why = contracted_floor({v:point(0) for v in range(4)},edges)
    assert alpha==F(1,8) and why=="two internal crossed chords"
    integer = {e:[(x,y,1) for x in DIGITS for y in DIGITS if a[x][y]] for e,a in edges.items()}
    hist,total = digit_sum_hist(4,integer)
    assert len(hist)==4**4 and 4**3*min(hist.values())>=alpha*total
    return len(hist),F(4**3*min(hist.values()),total)


def region_controls():
    results = []
    for graph in (nx.complete_bipartite_graph(5,5),nx.complete_multipartite_graph(4,4,1),nx.complete_graph(8)):
        weights = {tuple(sorted(e)):F(1,4) for e in graph.edges}
        bound,rule = region_floor(graph,weights)
        assert rule=="Ore degree ten" and bound==F(1,512)
        results.append((len(graph),graph.number_of_edges(),rule))
    for n in (12,20,40,80):
        weights = {tuple(sorted((i,(i+d)%n))):F(1,4) for i in range(n) for d in (1,2)}
        a,b = cotree_pair(graph_on(range(n),weights))
        actual = nx.Graph(list(weights))
        for c in (a,b):
            actual.remove_edges_from((c[j-1],v) for j,v in enumerate(c))
        assert set(a).isdisjoint(b) and nx.is_connected(actual)
        results.append((n,len(weights),"two cotree cycles"))
    return results


def printed(graph,rng):
    swap = (0,2,1,3)
    back = tuple(swap[-x%4] for x in DIGITS)
    negback = tuple(-y%4 for y in back)
    fresh = 2*len(graph)
    edges,frames = [],[]
    degrees = Counter()
    for v in graph:
        l,a,p,q,b,r = range(fresh,fresh+6)
        edges.extend(((2*v,l),(l,a),(a,p),(p,b),(a,q),(q,b),(b,r),(r,2*v+1)))
        frames.extend((swap,back,swap,back,swap,negback,swap,back))
        fresh += 6
    for v,w in graph.edges:
        u,z = 2*v+degrees[v]%2,2*w+degrees[w]%2
        degrees[v] += 1
        degrees[w] += 1
        a,p,q,b = range(fresh,fresh+4)
        edges.extend(((u,a),(a,p),(p,b),(a,q),(q,b),(b,z)))
        frames.extend(CORRIDOR)
        fresh += 4
    rows = signed_connection_rows(edges,frames,rng)
    cert = ContractedReturnRootLaw(rows)
    initial = quotient(cert.law)
    reduced = suppress_regions(*initial)
    sites,links,loops = projected_weights(*reduced)
    assert len(sites)==len(graph) and len(links)==graph.number_of_edges() and not loops
    assert set(links.values())=={F(1,4)} and cert.lower==F(1,512)
    assert not core_size(*initial) and not core_size(*reduced)
    for _ in range(3):
        assert not loss(literal_masks(rows),cert.draw(rng))
    return len(sites),len(rows),cert.reason,cert.lower


if __name__=="__main__":
    print("All orientation-averaged demand masses:",sign_conditioning(),flush=True)
    print("Internal crossed chords, all demands and true floor:",internal_chords(),flush=True)
    print("Ore exceptions and bounded-degree star controls:",region_controls(),flush=True)
    rng = Random(842217)
    print("Named contractions and floors:",printed(nx.complete_bipartite_graph(5,5),rng),
          printed(nx.circulant_graph(12,[1,2]),rng))
