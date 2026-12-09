"""Check arbitrary arrivals, cyclic directions, original signed words and point-label prices."""

from collections import Counter
from fractions import Fraction
from functools import partial
from itertools import combinations, product
from random import Random

import networkx as nx
import numpy as np
from scipy.optimize import linprog

from check_compact_sat_words_from_four_row_cores import received_trace
from check_three_shore_kernel_words_on_the_original_sat_print import (
    CELL, PORTS, incumbent_lp, joined_cells, normalized_edge, triangle_host,
)
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from inverting_the_fifteen_copy_fixed_phase_matching_print import small_or_binary_selection
from matching_projected_tables_on_numbered_sat_squares import matching_bits
from minimizing_planar_fano_bands import Factor, eliminate
from pair_multiplicities_and_nearest_profiles_on_compact_sat_matchings import (
    compact_multiplicity_word, tables_for_projection,
)
from positive_triple_probes_on_signed_cyclic_sat_matchings import fold_positive_probes, positive_probe_matching
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows, rainbow_word
from three_shore_exact_covers_from_equal_kernel_columns import (
    best_restricted_word, compact_kernel_word, exact_one_tests, kernel_matching, kernel_signatures,
    rational_matching,
)
from visible_sharing import kernel_basis


def exposed_cell():
    arrivals = {(s,e):27+2*j+s for j,pair in enumerate(PORTS) for s,e in enumerate(pair)}
    return [[arrivals.get((s,e),e) for e,t in enumerate(CELL) if t[s]==v]
            for s in range(3) for v in range(9)]


def certified_lp_pair(rows, n, i, j):
    """Check a rational feasible point or a Farkas linear combination for the two pins."""
    matrix = [[r.count(v) for v in range(n)] for r in rows]
    matrix.extend([[int(v==i) for v in range(n)], [int(v==j) for v in range(n)]])
    rhs = [1]*len(rows)+[1,0]
    a = np.array(matrix)
    b = np.array(rhs)
    primal = linprog(np.zeros(n), A_eq=a, b_eq=b, bounds=(0,None), method="highs")
    def rationals(values):
        return [Fraction(float(v)).limit_denominator(100000) for v in values]
    if primal.success:
        x = rationals(primal.x)
        assert min(x)>=0 and all(sum(c*y for c,y in zip(row,x,strict=True))==d
                                  for row,d in zip(matrix,rhs,strict=True))
        return True
    dual = linprog(np.zeros(len(rhs)), A_eq=b.reshape(1,-1), b_eq=[-1],
                   A_ub=-a.T, b_ub=np.zeros(n), bounds=(None,None), method="highs")
    assert dual.success
    y = rationals(dual.x)
    assert sum(c*z for c,z in zip(rhs,y,strict=True)) == -1
    assert all(sum(c*z for c,z in zip(col,y,strict=True))>=0 for col in zip(*matrix,strict=True))
    return False


def local_certificates():
    rows = exposed_cell()
    local = nx.Graph()
    for r in rows:
        local.add_edges_from(combinations(r,2))
    assert len(local)==33 and nx.is_connected(local)
    history = []
    labels, pins = fold_positive_probes(rows,range(1,34),{},history=history)
    layers = [i//9 if i<27 else (i-27)//2 for i in range(33)]
    def expected(names):
        return all((names[i]==names[j])==(layers[i]==layers[j]) for i,j in combinations(range(33),2))
    assert not pins and history==[(n,0) for n in (24,20,15,5,3)] and expected(labels)
    basis = kernel_basis([sum(1<<e for e in r) for r in rows],33)
    signatures = [tuple(v>>e & 1 for v in basis) for e in range(33)]
    numbers = {s:i for i,s in enumerate(sorted(set(signatures)),1)}
    linear_history = []
    result = fold_positive_probes(rows,[numbers[s] for s in signatures],{},rounds=3,history=linear_history)
    assert len(numbers)==21 and linear_history==[(15,0),(5,0),(3,0)] and expected(result[0])
    masks = [{e for e,tag in enumerate(layers) if tag==j} for j in range(3)]
    assert all(all(sum(e in mask for e in r)==1 for r in rows) for mask in masks)
    # A single-tag LP can be fractional. Give the competitor a second Boolean pin and a new fold.
    names = list(range(33))
    certs = Counter()
    counts = []
    for _ in range(2):
        n = len(set(names))
        current_rows = [tuple(names[e] for e in r) for r in rows]
        same = nx.Graph()
        same.add_nodes_from(range(n))
        for i,j in combinations(range(n),2):
            for a,b in ((i,j),(j,i)):
                feasible = certified_lp_pair(current_rows,n,a,b)
                certs[feasible] += 1
                if feasible:
                    break
            else:
                same.add_edge(i,j)
        tag = {v:k for k,c in enumerate(sorted(nx.connected_components(same),key=min)) for v in c}
        names = [tag[v] for v in names]
        counts.append(len(set(names)))
    assert counts==[4,3] and expected(names) and sum(certs.values())==658
    print("33 independently exposed choices",history,"binary then probes",linear_history,
          "boxed LP",counts,"rational certificates",certs,flush=True)


def cyclic_rows(graph, *, layers=None):
    edges = {normalized_edge(i,j) for i,j in graph.edges}
    return joined_cells(graph,transfers=(edges,edges),layers=layers)


def triangle_frames(graph, *, donors, seed):
    rng = Random(seed)
    layers = {}
    for v in sorted(graph):
        if v//3 in donors:
            first = 3*(v//3)+(v-1)%3
            second = 3*(v//3)+(v+1)%3
            third, = set(graph[v])-{first,second}
            layers[v] = [first,second,third]
        else:
            layers[v] = rng.sample(sorted(graph[v]),3)
    return layers


DIRECTION = (1,0,0,0,0,-1,1,0,0, -1,0,0,-1,-1,0,-1,0,0, 0,1,0,0,1,1,0,0,0)


def internal_directions(triples, logical, k, donors):
    rows,_,_ = kernel_signatures(triples,9*k)
    count = 0
    for d in donors:
        indices = range(81*d,81*d+81)
        offset = {e:DIRECTION[e%27] for e in indices if DIRECTION[e%27]}
        assert all(sum(offset.get(e,0) for e in r)==0 for r in rows)
        for p in (0,2):
            def tag(e):
                digit = offset.get(e,0)
                return logical[e], (digit%p if p else digit)
            for cell in range(3*d,3*d+3):
                port = 27*cell+1
                incident = [r for r in rows if port in r]
                assert len({tuple(sorted(tag(e) for e in r)) for r in incident})==3
                count += 1
    return count


def direct_elimination(rows, signatures):
    """Apply the existing binary factor eliminator to the small full input after affine folding."""
    labels = {s:i for i,s in enumerate(sorted(set(signatures)),1)}
    names = [labels[s] for s in signatures]
    pins = {labels[0]:1} if 0 in labels else {}
    tests = exact_one_tests(rows,names,pins)
    factors = [Factor(scope,{w:int(w not in opts) for w in product((0,1),repeat=len(scope))})
               for scope,opts in tests.items()]
    graph = nx.Graph()
    graph.add_nodes_from(names)
    for scope in tests:
        graph.add_edges_from(combinations(scope,2))
    order = []
    while graph:
        v = min(graph, key=lambda i:(sum(not graph.has_edge(j,k) for j,k in combinations(graph[i],2)),
                                     graph.degree(i),i))
        graph.add_edges_from(combinations(tuple(graph[v]),2))
        order.append(v)
        graph.remove_node(v)
    cost,bits,width = eliminate(factors,order)
    return cost,{e for e,v in enumerate(names) if bits[v]},width


def compact_baselines(raw, *, small):
    model = RainbowSource(raw)
    q = model.q
    rows,modes,dim = kernel_signatures(model.triples,q)
    binary = kernel_matching(q,model.triples)
    real = rational_matching(q,model.triples)
    assert binary.status==real.status=="above two uses"
    lp = incumbent_lp(rows,3*q)
    if lp is not None:
        assert literal_score(raw,model.old_word(lp))==0
    assert compact_multiplicity_word(raw)[1] is None
    assert rainbow_word(model.triples,q) is None
    assert small_or_binary_selection(dict(enumerate(rows))) is None
    assert all(tables_for_projection(q,model.triples,i,j) is None for i,j in combinations(range(3),2))
    if small:
        count = 0
        for mask in range(1<<dim):
            selected = {e for e,s in enumerate(modes) if (s&mask).bit_count()%2==0}
            if all(sum(e in selected for e in r)==1 for r in rows):
                count += 1
                assert literal_score(raw,model.old_word(selected))==0
        cost,selected,width = direct_elimination(rows,modes)
        assert cost==0 and count>0 and literal_score(raw,model.old_word(selected))==0
        print("small full kernel / direct cycle-factor DP",1<<dim,count,width,flush=True)
    return model, binary, real, lp


def positive_case(base, donors, seed, *, native=False, small=False):
    if base is None:
        graph = nx.complete_graph(4)
        q,triples,logical = cyclic_rows(graph)
    else:
        graph,_ = triangle_host(base)
        q,triples,logical = cyclic_rows(graph,layers=triangle_frames(graph,donors=donors,seed=561))
        assert internal_directions(triples,logical,len(graph),donors) == 6*len(donors)
    k = len(graph)
    raw,_ = transformed(printed_rows(q,triples),Random(seed))
    model,binary,real,lp = compact_baselines(raw,small=small)
    history = []
    fit,old = compact_kernel_word(raw,solver=partial(positive_probe_matching,history=history))
    assert fit.status=="perfect" and literal_score(raw,old)==0
    assert fit.max_uses<=2
    if base is not None:
        assert (fit.classes,fit.constraints)==(3*k//2,k)
        assert binary.dimension>=k//2+1+len(donors) and real.dimension>=k//2+len(donors)
    restricted,approximate = best_restricted_word(raw)
    flow = model.source.robust_word().word
    loss = literal_score(raw,flow)
    assert literal_score(raw,approximate)==restricted[0] and 3*restricted[0]>=k
    print("signed cyclic",k,len(donors),seed,"nullities",binary.dimension,real.dimension,"old uses",
          binary.max_uses,real.max_uses,"LP",lp is not None,"fold",history,"raw losses",
          0,restricted[0],loss,flush=True)
    if native:
        for decorated in (False,True):
            named = [complete_native(raw,w,decorated) for w in (old,approximate,flow)]
            assert [x[2] for x in named]==[0,restricted[0],loss]
            print("cyclic direct",k,decorated,named,flush=True)
        trace = received_trace(model.source,Random(174501),core_weight=3,supplied_old=old,
                               compare_old_words=(approximate,flow))
        print("cyclic folded support",k,trace,flush=True)
    return lp is not None


def forced_odd_triangles():
    graph = nx.Graph()
    for i in range(6):
        graph.add_edge(i,3*(i//3)+(i+1)%3)
        graph.add_edge(i,6+i)
        cap = 12+5*i
        graph.add_edges_from((cap+a,cap+b) for a,b in combinations(range(4),2) if (a,b)!=(0,1))
        graph.add_edges_from(((cap,cap+4),(cap+1,cap+4),(cap+4,6+i)))
    graph.add_edges_from((6+i,9+i) for i in range(3))
    return graph


def inconsistent_cycle():
    graph = forced_odd_triangles()
    assert nx.is_connected(graph) and set(dict(graph.degree()).values())=={3}
    assert len(nx.max_weight_matching(graph,maxcardinality=True))==20 and len(graph)==42
    q,triples,logical = cyclic_rows(graph)
    raw,naming = transformed(printed_rows(q,triples),Random(26))
    history = []
    dec,old = compact_kernel_word(raw,solver=partial(positive_probe_matching,history=history))
    assert old is None and dec.status=="infeasible"
    # On each center triangle its three external edges were excluded by forced bridges.
    factors = [Factor((i,(i+1)%3),{(a,b):int(a+b!=1) for a,b in product((0,1),repeat=2)})
               for i in range(3)]
    min_cost,_,width = eliminate(factors,range(3))
    assert min_cost==1 and width==3
    matching = {normalized_edge(i,j) for i,j in nx.max_weight_matching(graph,maxcardinality=True)}
    indexed = {e for e,edge in enumerate(logical) if edge in matching}
    assert len(indexed)==q-18 and all(len({triples[e][s] for e in indexed})==q-18 for s in range(3))
    word = {abs(naming[3*e+1+j]):int((e in indexed)==(j==0)) ^ int(naming[3*e+1+j]<0)
            for e in range(3*q) for j in range(3)}
    assert literal_score(raw,word)==36
    scores = [complete_native(raw,word,dec) for dec in (False,True)]
    assert [s[2] for s in scores]==[36,36]
    print("42-cell inconsistent cycle",len(raw),history,"direct pinned-cycle minimum",min_cost,
          "supplied matching named scores",scores,flush=True)


def split_torus(side):
    base = nx.Graph()
    def site(i,j):
        return 2*((i%side)*side+j%side)
    for i,j in product(range(side),repeat=2):
        v = site(i,j)
        base.add_edges_from(((v,v+1),(v+1,site(i+1,j)),(v+1,site(i,j+1))))
    assert set(dict(base.degree()).values())=={3} and nx.node_connectivity(base)==3
    return base


def balanced_connector_control(count):
    graph,external = triangle_host(nx.complete_graph(4))
    for u,v in sorted(external)[:count]:
        start = len(graph)
        graph.remove_edge(u,v)
        graph.add_edges_from((start+i,start+3+j) for i,j in product(range(3),repeat=2) if (i,j)!=(0,0))
        graph.add_edges_from(((u,start),(v,start+3)))
    q,triples,_ = joined_cells(graph)
    raw,_ = transformed(printed_rows(q,triples),Random(1037))
    model = RainbowSource(raw)
    rows,signatures,_ = kernel_signatures(model.triples,q)
    labels = {s:i for i,s in enumerate(sorted(set(signatures)),1)}
    names = [labels[s] for s in signatures]
    n = len(labels)
    tests = exact_one_tests(rows,names,{})
    freq = Counter(v for scope in tests for v in scope)
    high = {v for v,f in freq.items() if f>2}
    assert len(high)==count and all(freq[v]==4 for v in high)
    assert kernel_matching(q,model.triples).status==rational_matching(q,model.triples).status=="above two uses"
    if count==1:
        # On the actual quotient, test whether either pair of names can still be identified by two box pins.
        equations = [tuple(v-1 for v in scope) for scope in tests]
        assert all(certified_lp_pair(equations,n,i,j) or certified_lp_pair(equations,n,j,i)
                   for i,j in combinations(range(n),2))

    parts = nx.Graph()
    parts.add_nodes_from(tests)
    for v in freq.keys()-high:
        incident = [scope for scope in tests if v in scope]
        parts.add_edges_from(combinations(incident,2))
    outer = dict(tests)
    saved = []
    for scopes in nx.connected_components(parts):
        boundary = set().union(*scopes) & high
        if len(scopes)!=6 or len(boundary)!=1:
            continue
        g, = boundary
        local = {scope:tests[scope] for scope in scopes}
        lifts = [matching_bits(n,local|{(g,):{(value,)}}) for value in (0,1)]
        saved.append((g,set().union(*scopes)-{g},lifts))
        for scope in scopes:
            del outer[scope]
    bits = matching_bits(n,outer)
    for g,local,lifts in saved:
        bits.update({v:lifts[bits[g]][v] for v in local})
    assert len(saved)==count and all(tuple(bits[v] for v in s) in opts for s,opts in tests.items())
    selected = {e for e,v in enumerate(names) if bits[v]}
    word = model.old_word(selected)
    assert literal_score(raw,word)==0
    results = [complete_native(raw,word,decorated) for decorated in (False,True)]
    assert [r[2] for r in results]==[0,0]
    print("unchanged boundary matching on tubes",len(raw),n,count,results,flush=True)


if __name__=="__main__":
    local_certificates()
    assert positive_case(None,set(),2990,small=True)
    for base in (nx.complete_graph(4),nx.cubical_graph(),nx.circular_ladder_graph(7)):
        donors = set(range(0,len(base),2))
        assert not positive_case(base,donors,2991,native=len(base)!=8)
    base = split_torus(3)
    positive_case(base,set(range(0,len(base),2)),2991)
    inconsistent_cycle()
    for count in (1,3):
        balanced_connector_control(count)
