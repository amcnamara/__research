"""Eight-cycle extraction, an exhaustive hybrid spectrum, and full signed-source controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from check_root_support_on_mixed_quaternary_additions import conserved_rows, permutation_matrix
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from eight_cycles_for_mixed_quaternary_root_trials import cycle_edges, return_pair
from reducing_all_closed_quaternary_additions import AllClosedQuaternaryLaw, reduce_component
from root_support_on_mixed_quaternary_additions import DIGITS, point


def island_graph(kind,mode,rng):
    rings = [tuple(range(13*i,13*i+13)) for i in range(8)]
    graph = nx.Graph()
    used = set()
    extra = 106
    for ring in rings:
        graph.add_edges_from(cycle_edges(ring))
    graph.add_edge(104,105)
    def island(ports,style):
        nonlocal extra
        used.update(ports)
        if style=="edge":
            graph.add_edge(*ports)
        elif style=="tree":
            graph.add_edges_from((extra,v) for v in ports)
            extra += 1
        else:
            vertices = list(range(extra,extra+4))
            graph.add_edges_from(combinations(vertices,2))
            graph.add_edges_from(zip(ports,vertices))
            extra += 4
    if kind in ("two thetas","hybrid"):
        for i in range(2 if kind=="two thetas" else 1):
            indices = (1,5,9) if mode=="tree" else (1,5)
            island(tuple(rings[i][j] for j in indices),mode)
    if kind=="paired islands":
        for i,j in combinations(range(8),2):
            chosen = [rings[i][j],rings[j][i]]
            style = mode if (i,j) in ((0,1),(4,5)) else "edge"
            if style=="tree":
                chosen.append(rings[i][9])
            island(chosen,style)
    for ring in rings:
        for i,v in enumerate(ring):
            if v not in used:
                graph.add_edge(v,104+i%2)
    perm = dict(zip(graph,rng.sample(list(graph),len(graph))))
    return nx.relabel_nodes(graph,perm),[tuple(perm[v] for v in ring) for ring in rings]


def verify_theta(g,theta):
    u,v = theta[0]
    assert len(theta[0])==2 and g.has_edge(u,v)
    seen = {u,v}
    for path in theta[1:]:
        assert path[0]==u and path[-1]==v and len(path)>=3 and len(path)==len(set(path))
        assert all(g.has_edge(a,b) for a,b in zip(path,path[1:])) and seen.isdisjoint(path[1:-1])
        seen.update(path)
    return seen


def structural_controls():
    rng = Random(691517)
    stats = Counter()
    for kind,mode in product(("two cycles","hybrid","two thetas","paired islands"),("edge","tree","cyclic")):
        for _ in range(4):
            graph,rings = island_graph(kind,mode,rng)
            label,a,b = return_pair(graph,rings)
            assert label==kind
            test = graph.copy()
            if kind=="two cycles":
                assert set(a).isdisjoint(b)
                test.remove_edges_from(cycle_edges(a)+cycle_edges(b))
            elif kind=="hybrid":
                assert verify_theta(graph,a).isdisjoint(b)
                test.remove_edges_from(cycle_edges(b))
            else:
                assert verify_theta(graph,a).isdisjoint(verify_theta(graph,b))
            assert nx.is_connected(test)
            stats[kind] += 1
    return stats


def digit_sum_hist(n,edges):
    hist = {(0,)*n:1}
    total = 1
    for (u,v),law in edges.items():
        nxt = Counter()
        total *= sum(w for _,_,w in law)
        for state,mass in hist.items():
            for x,y,w in law:
                key = list(state)
                key[u],key[v] = (state[u]+x)%4,(state[v]+y)%4
                nxt[tuple(key)] += mass*w
        hist = nxt
    assert sum(hist.values())==total
    return hist,total


def hybrid_spectra():
    rng = Random(177231)
    shapes = [(0,1),(0,2),(1,2),(0,3),(1,3),(4,5),(5,6),(4,6),(2,4),(0,5),(1,6)]
    frames = list(permutations(DIGITS))
    crossed = [f for f in frames if (f[0]-f[2])%2]
    results = []
    for mixed in (False,True):
        edges = {}
        for edge in shapes:
            f = rng.choice(crossed if edge in ((0,1),(4,5)) else frames)
            g = rng.choice(frames)
            hist = Counter({(x,f[x]):1 for x in DIGITS})
            if mixed:
                hist.update({(x,g[x]):3 for x in DIGITS})
            edges[edge] = [(x,y,w) for (x,y),w in hist.items()]
        hist,total = digit_sum_hist(7,edges)
        assert len(hist)==4**7
        smallest = F(4**6*min(hist.values()),total)
        lower = F(1,64*(16 if mixed else 1))
        assert smallest>=lower
        results.append((len(hist),smallest,lower))
    return results


def contraction_controls():
    rng = Random(848166)
    frames = list(permutations(DIGITS))
    shape = [(0,1),(1,2),(0,2),(2,3),(1,3)]
    tested = 0
    for _ in range(4):
        edges,integer = {},{}
        for e in shape:
            f = rng.choice(frames)
            g = tuple((v+2)%4 for v in f)
            if e==(0,1):
                f,g = tuple(DIGITS),tuple((x+2)%4 for x in DIGITS)
            mat = tuple(tuple(F(3*(y==f[x])+(y==g[x]),4) for y in DIGITS) for x in DIGITS)
            edges[e] = mat
            integer[e] = [(x,y,int(4*mat[x][y])) for x,y in product(DIGITS,repeat=2) if mat[x][y]]
        hist,total = digit_sum_hist(4,integer)
        for demand in product(DIGITS,repeat=4):
            charges,links = reduce_component({v:point(-a) for v,a in enumerate(demand)},edges)
            assert len(charges)==1 and not links
            assert next(iter(charges.values()))[0]==F(4**3*hist.get(demand,0),total)
            tested += 1
    return tested


def names_and_counts():
    rng = Random(70991)
    stats = []
    for rep in range(4):
        edges = cycle_matching(6)
        rows = conserved_rows(edges,rep) if rep<2 else make_rows(edges,set(range(len(edges))),rng,general=True)
        names = max(abs(x) for row in rows for x in row)+3
        cert = AllClosedQuaternaryLaw(rows,names=names)
        true = sum(cert.law.tree_trial(ds) is not None for ds in product(DIGITS,repeat=len(cert.law.chords)))
        true *= 2**len(cert.law.padding)
        est = cert.relative_named_count(F(1,2),1,rng=rng)
        assert abs(est-true)<=F(true,2)
        if true:
            for _ in range(5):
                assert not loss(literal_masks(rows),cert.draw(rng))
        stats.append((true,est))
    return stats


if __name__=="__main__":
    print("Extracted and independently verified eight-cycle returns:",structural_controls(),flush=True)
    print("Complete hybrid demand tables and floors:",hybrid_spectra(),flush=True)
    print("Full normalized contractions:",contraction_controls(),flush=True)
    print("Actual padded named counts and geometric estimates:",names_and_counts())
