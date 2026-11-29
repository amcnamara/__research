"""Exhaust the two-port laws, the cost of vertex pins, and the ordinary and full named lifts."""

from collections import Counter
from itertools import combinations,product
from random import Random

import networkx as nx

from check_graphic_row_syndromes_on_signed_pivot_clauses import literal_girth
from check_rank_perturbations_across_disjoint_balanced_tables import spaces
from check_regular_matroids_in_one_balanced_clone_table import cycle_print
from check_sat_loss_at_five_row_junctions import print_native
from interpolating_a_basis_of_the_original_pivot_parities import odd_target
from signed_population_classes_on_robust_row_inputs import loss
from two_edge_ports_on_the_original_signed_pivot_rows import (
    decode_original,decode_printed,fixed_phases,minimum_links,split_pivots,support)


def labels(forms,word):
    return sum((sum(word[v] for v in row)%2) << j for j,row in enumerate(forms))


def port_laws():
    rows = [(1,-3,4),(-1,4,5),(1,5,-6),(-1,6,3),
            (-2,3,4),(2,-4,5),(-2,5,6),(2,6,-3)]
    ports,phases = split_pivots(rows,[1,2])
    forms = [support((*a,*b)) for a,b in ports]
    names = list(range(1,7))
    vertices = sorted({v for row in forms for v in row})
    ordinary = [tuple(map(abs,r)) for r in rows]
    old = Counter(labels(ordinary,dict(zip(names,x))) for x in product(range(2),repeat=len(names)))
    center = Counter()
    inputs = 0
    for bits in product(range(2),repeat=len(vertices)):
        z = dict(zip(vertices,bits))
        x = z.copy()
        x.update({p:z[u]^z[v] for p,(u,v) in phases.items()})
        y = labels(forms,z)
        assert y==labels(ordinary,x)
        center[y] += 1
        inputs += len(rows)
    assert center=={y:4*n for y,n in old.items()}
    for h in range(1 << len(rows)):
        assert min((y^h).bit_count() for y in old)==min((y^h).bit_count() for y in center)
    hist = Counter((a^b,c^d) for a,b,c,d in product(range(2),repeat=4))
    assert set(hist.values())=={4}
    for target in (0,1):
        leaf = [(a,b) for a,b in product(range(2),repeat=2) if a^b==target]
        for i in range(2):
            assert sum(leafword[i] for leafword in leaf)*len(list(hist))==len(leaf)*sum(w[i] for w in hist)
        assert all((a^b)==target for a,b in leaf)
        for a,b,c in product(range(2),repeat=3):
            assert (a^b)^(b^c)==a^c
    return inputs,len(old),1 << len(rows)


def partitions(n):
    """Enumerate equivalence relations by their restricted growth strings."""
    def extend(labels):
        if len(labels)==n:
            yield labels
        else:
            for x in range(2+max(labels)):
                yield from extend((*labels,x))
    yield from extend((0,))


def subfamilies_min(costs,width):
    """A certificate for a family also certifies each of its subsets."""
    for j in range(width):
        bit = 1 << j
        for subset in range(1 << width):
            if not subset & bit:
                costs[subset] = min(costs[subset],costs[subset | bit])


def rank_controls(n):
    quads = list(combinations(range(n),4))
    masks = [sum(1 << i for i in row) for row in quads]
    width = len(quads)
    pins = [n]*(1 << width)
    for p in partitions(n):
        covered = sum((len({p[i] for i in row})<4) << j for j,row in enumerate(quads))
        pins[covered] = min(pins[covered],n-len(set(p)))
    subfamilies_min(pins,width)
    aligned = [n]*(1 << width)
    for space in spaces(n-1):
        even = [x|((x.bit_count()%2) << (n-1)) for x in space]
        covered = sum(any((q^x).bit_count()<=2 for x in even) << j for j,q in enumerate(masks))
        aligned[covered] = min(aligned[covered],len(even).bit_length()-1)
    subfamilies_min(aligned,width)
    for a,r in zip(aligned,pins):
        assert a<=r<=3*a
    if n==6:
        assert (aligned[-1],pins[-1])==(1,3)
    rng = Random(1361+n)
    sampled = {0,len(pins)-1,*rng.sample(range(len(pins)),min(768,len(pins)))}
    trials = 0
    for family in sampled:
        chosen = [row for j,row in enumerate(quads) if family>>j & 1]
        r = pins[family]
        assert minimum_links(chosen,r-1) is None
        links = minimum_links(chosen,r)
        assert len(links)==r
        for setting in range(1 << r):
            mapping = fixed_phases(range(n),links,setting)
            roots = sorted({u for u,b in mapping.values()})
            for bits in product(range(2),repeat=len(roots)):
                z = dict(zip(roots,bits))
                full = {v:z[u]^b for v,(u,b) in mapping.items()}
                for row in chosen:
                    endpoints = support(mapping[v][0] for v in row)
                    assert len(endpoints)<=2
                    corrected = sum(z[u] for u in endpoints)+sum(mapping[v][1] for v in row)
                    assert (corrected-sum(full[v] for v in row))%2==0
                    trials += 1
    return len(pins),len(sampled),trials


def cross_pairs():
    checked = []
    for k in (1,2,7,30,128):
        rows = [(0,2*i+2,1,2*i+3) for i in range(k)]
        assert len(minimum_links(rows,1))==1
        for choices in range(min(1 << k,128)):
            graph = nx.Graph()
            for i,(a,b,c,d) in enumerate(rows):
                graph.add_edge(*((a,b) if choices>>i & 1 else (c,d)))
            assert nx.is_forest(graph) and len(graph.edges)==k
        checked.append(k)
    return checked


def pivot_ring(k):
    pivots = range(1,k+1)
    next_site = 2*k+1
    rows = []
    for i,p in enumerate(pivots):
        for j in range(30):
            if j<2:
                b = k+1+(i-j)%k
            else:
                b = next_site
                next_site += 1
            c = next_site
            next_site += 1
            rows.append((p,-b,c) if j<15 else (-p,b,c))
    ports,phases = split_pivots(rows,pivots)
    graph = nx.Graph()
    graph.add_edges_from(e for port in ports for e in port)
    assert nx.is_bipartite(graph) and len(graph.edges)==2*len(rows)
    assert max(dict(graph.degree()).values())==30
    g = nx.girth(nx.k_core(graph,k=2))
    assert g==2*k and literal_girth(rows)==4*k
    forms = [support((*a,*b)) for a,b in ports]
    assert minimum_links(forms,k-1) is None
    assert len(minimum_links(forms,k))==k
    x = Random(k)
    for _ in range(30):
        bits = {v:x.randrange(2) for v in graph}
        original = bits.copy()
        original.update({p:bits[a]^bits[b] for p,(a,b) in phases.items()})
        assert labels(forms,bits)==labels([list(map(abs,r)) for r in rows],original)
    return k,len(rows),g


def named_fano():
    rows,paths,pivots = cycle_print(list(range(1,8)),44,7,613)
    assert len(rows)>4096
    targets = [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]
    forms = [None]*len(rows)
    fresh = 4
    for j,path in enumerate(paths):
        u = targets[j][0] if j<6 else 0
        for e in path[:-1]:
            forms[e] = (u,fresh)
            u = fresh
            fresh += 1
        forms[path[-1]] = (u,targets[j][1]) if j<6 else (u,1,2,3)
    for i,row in enumerate(forms):
        if row is None:
            forms[i] = (0,fresh)
            fresh += 1
    # One wrong logical label is a nonzero coset. Keep the pivot polarities intact.
    e = paths[0][0]
    p,b,c = rows[e]
    rows[e] = (p,b,-c)
    assert sum(odd_target(r) for r in rows)==1
    rng = Random(90221)
    names = sorted({abs(v) for r in rows for v in r})
    renamed = names.copy()
    rng.shuffle(renamed)
    gauge = {v:w*rng.choice((-1,1)) for v,w in zip(names,renamed)}
    order = list(range(len(rows)))
    rng.shuffle(order)
    rows = [tuple(gauge[abs(v)]*(1 if v>0 else -1) for v in rows[i]) for i in order]
    forms = [forms[i] for i in order]
    assert len(pivots)*30==len(rows)
    assert minimum_links(forms,0) is None
    result = decode_original(rows,forms)
    links,errors,failed,word = result
    assert len(links)==1 and failed==loss(rows,word)<=errors<3*len(rows)/32
    assert errors>=1 and set(word)==set(names)
    invalid = forms.copy()
    invalid[forms.index(next(q for q in forms if len(q)==4))] = ()
    assert decode_original(rows,invalid) is None
    physical = []
    for decorated in (False,True):
        printed = [r for gadget in print_native(rows,decorated)[2] for r in gadget]
        full,(p,e,v,_) = decode_printed(printed,forms)
        assert len(p)==1 and loss(printed,full)==v<=e<3*len(rows)/32
        physical.append((len(printed),e,v))
    return len(rows),errors,failed,physical


if __name__=="__main__":
    print("pointwise port identities, distinct native words and signed optima",port_laws())
    print("aligned rank and link rank, exact branches, signed leaf evaluations",[rank_controls(n) for n in (5,6)])
    print("one cross comparison versus independent owned-edge pins",cross_pairs())
    print("strict ring ranks, original rows and hub girths",[pivot_ring(k) for k in (3,5,9,16)])
    print("named Fano rows, original parities and failures, complete printed scores",named_fano())
