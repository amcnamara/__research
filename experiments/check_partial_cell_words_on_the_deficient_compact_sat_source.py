"""Verify anonymous partial words, ordinary competitors and the full compact matching price."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import factorial
from random import Random

import networkx as nx

from check_positive_probes_and_cyclic_ports_on_the_original_sat_verifier import (
    cyclic_rows, forced_odd_triangles, split_torus,
)
from check_compact_sat_words_from_four_row_cores import received_trace
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from minimizing_planar_fano_bands import Factor, eliminate
from partial_three_shore_sat_words_from_received_cell_choices import partial_matching_word
from positive_triple_probes_on_signed_cyclic_sat_matchings import positive_probe_matching
from projected_clause_labels_on_the_compact_sat_source import collision_limits, tuple_price_enclosure
from rainbow_matchings_in_the_compact_sat_source import buckets, printed_rows
from three_shore_exact_covers_from_equal_kernel_columns import best_restricted_word


def greedy_packing(model, order, start=()):
    chosen = set(start)
    touched = [{model.triples[e][s] for e in chosen} for s in range(3)]
    for e in order:
        if not any(v in shore for v,shore in zip(model.triples[e],touched,strict=True)):
            chosen.add(e)
            for v,shore in zip(model.triples[e],touched,strict=True):
                shore.add(v)
    return chosen


def price(hist, u):
    eta = Fraction(1,2**25)
    lo,hi = tuple_price_enclosure(hist,u,52)
    return lo-55*eta-eta**2/(4*(1-eta)),hi+55*eta


def check_raw_one_loss_cap(raw):
    """Give every original numbered clause a separate relaxation, with total budget one."""
    import z3
    solver = z3.SolverFor("QF_FD")
    sites = {v:z3.Bool(f"x{v}") for v in sorted({abs(lit) for row in raw for lit in row})}
    exceptions = []
    for i,row in enumerate(raw):
        exception = z3.Bool(f"u{i}")
        exceptions.append(exception)
        solver.add(z3.Or(exception,*(sites[v] if v>0 else z3.Not(sites[-v]) for v in row)))
    solver.add(z3.AtMost(*exceptions,1))
    assert solver.check()==z3.unsat
    print("unrestricted original loss at most one: unsatisfiable",len(sites),len(raw),
          z3.get_version_string(),flush=True)


def best_immovable_packing(model, initial):
    """Maximize the number of further disjoint triples on each remaining component."""
    chosen = set(initial)
    occupied = {(s,v) for e in chosen for s,v in enumerate(model.triples[e])}
    conflicts = nx.Graph()
    for e,triple in enumerate(model.triples):
        names = [(s,v) for s,v in enumerate(triple)]
        if occupied.isdisjoint(names):
            conflicts.add_edges_from(((3,e),name) for name in names)
    counts = []
    for part in nx.connected_components(conflicts):
        edges = sorted(e for s,e in part if s==3)
        x_index, y_index = ({v:j for j,v in enumerate(sorted(v for s,v in part if s==i))}
                            for i in (0,1))
        fibers = defaultdict(list)
        for e in edges:
            x,y,z = model.triples[e]
            fibers[z].append((1 << x_index[x],1 << y_index[y],e))
        layers = [fibers[z] for z in sorted(fibers)]

        @cache
        def fit(z,x_used,y_used):
            if z==len(layers):
                return ()
            best = fit(z+1,x_used,y_used)
            for x,y,e in layers[z]:
                if x & x_used or y & y_used:
                    continue
                candidate = (e,*fit(z+1,x_used|x,y_used|y))
                if len(candidate)>len(best):
                    best = candidate
            return best

        extension = fit(0,0,0)
        counts.append((len(edges),len(extension)))
        chosen.update(extension)
        fit.cache_clear()
    return chosen,counts


def fit_uncovered_colors(model, packing):
    """Freeze the selected color groups. Run ordinary elimination on the remaining factors."""
    chosen = set(packing)
    triples = model.triples
    all_edges = range(len(triples))
    colors = {triples[e][2] for e in chosen}
    active = {e for e,t in enumerate(triples) if t[2] not in colors}
    factors = []
    primal = nx.Graph()
    primal.add_nodes_from(active)
    for shore in range(3):
        for group in buckets(triples,all_edges,shore).values():
            if not chosen.isdisjoint(group):
                continue
            names = tuple(e for e in group if e in active)
            if not names:
                raise AssertionError("no free name in an uncovered group")
            if shore==2:
                table = {bits:max(0,sum(bits)-1)+2*(sum(bits)==3)
                         for bits in product((0,1),repeat=len(names))}
            else:
                table = {bits:int(not any(bits)) for bits in product((0,1),repeat=len(names))}
            factors.append(Factor(names,table))
            primal.add_edges_from(combinations(names,2))
    widths = []
    for part in nx.connected_components(primal):
        graph = primal.subgraph(part).copy()
        order = []
        while graph:
            site = min(graph,key=lambda v:(graph.degree(v),v))
            graph.add_edges_from(combinations(list(graph[site]),2))
            graph.remove_node(site)
            order.append(site)
        local = [f for f in factors if f.sites[0] in part]
        optimum,bits,width = eliminate(local,order)
        assert sum(f.value(bits) for f in local)==optimum==1
        widths.append((len(part),width))
        chosen.update(e for e,bit in bits.items() if bit)
    assert model.label_price(chosen)==len(widths)
    return chosen,widths


def extract_deficiency_bound(result, selected):
    """Use only undamaged cells to exhibit a logical matching with at most F omissions."""
    cells = result.cells
    triples = cells.model.triples
    graph = cells.graph
    owner = {e:v for (v,_),r in cells.options.items() for e in r.triples}
    incidences = defaultdict(list)
    for e,t in enumerate(triples):
        for s,v in enumerate(t):
            incidences[s,v].append(e)
    faults = Counter()
    empty = 0
    for names in incidences.values():
        count = len(selected.intersection(names))
        if count!=1:
            block,votes = Counter(owner[e] for e in names).most_common(1)[0]
            assert votes>=2
            faults[block] += 1
            empty += count==0
    good = {}
    for v in graph:
        if not faults[v]:
            targets = [w for w in graph[v] if cells.options[cells.mates[v,w]].triples<=selected]
            assert len(targets)==1
            good[v] = targets[0]
    used = set()
    incoming = defaultdict(list)
    for v,w in good.items():
        if w in good:
            assert good[w]==v
            used.update((v,w))
        else:
            incoming[w].append(v)
    for w,sources in incoming.items():
        used.update((w,sources[0]))
        if len(sources)==3:
            assert faults[w]>=2
    lost = len(graph)-len(used)
    assert result.deficiency<=lost<=sum(faults.values())<=3*cells.model.price(selected)-empty
    return max(map(len,incoming.values()),default=0),lost,sum(faults.values())


def folded_traces(result, words):
    model = result.cells.model.source
    touched = set()
    for labels,word in ((result.labels,result.word),(result.layer_labels,result.layer_word)):
        for scope,label in labels.items():
            changed = local_word(scope,word)^label
            touched.update(v for j,v in enumerate(scope) if changed >> j & 1)
    assert 2<=len(touched)<=4
    for pool in (None,sorted(touched)):
        trace = received_trace(model,Random(931418),core_weight=3,supplied_old=result.word,
                               compare_old_words=words,compare_local_labels=(result.layer_labels,),
                               require_perfect=False,site_pool=pool)
        assert trace[2][0][1:]==trace[2][1][1:]
        print("supported five-tag trace",pool is not None,trace,flush=True)


def source_only_42():
    q,triples,_ = cyclic_rows(forced_odd_triangles())
    raw,_ = transformed(printed_rows(q,triples),Random(26))
    check_raw_one_loss_cap(raw)
    result = partial_matching_word(raw)
    model = result.cells.model
    assert result.deficiency==2 and result.histogram==(3400,2,0)
    assert positive_probe_matching(q,model.triples).status=="infeasible"
    restricted,maximum_word = best_restricted_word(raw)
    order = range(3*q)
    greedy = greedy_packing(model,order)
    augmented = greedy_packing(model,order,result.packing)
    extended,local_optima = best_immovable_packing(model,result.packing)
    assert local_optima==[(21,8)]*2
    fitted,widths = fit_uncovered_colors(model,result.packing)
    assert len(widths)==2 and all(size==27 for size,_ in widths)
    print("best immutable packing extensions and conditional color fits",local_optima,widths,flush=True)
    competitors = (model.old_word(result.packing),model.old_word(greedy),model.old_word(augmented),
                   maximum_word,model.source.robust_word().word,model.old_word(extended),model.old_word(fitted,pay=False))
    words = (result.word,result.layer_word,*competitors)
    raw_costs = [literal_score(raw,w) for w in words]
    assert raw_costs[:3]==[2,4,36] and raw_costs[-2:]==[4,2]
    print("signed 42-cell raw, repaired/layer/empty/plain packing/augmented packing/restricted/flow/best extension/frozen colors",
          raw_costs,flush=True)
    for decor in (False,True):
        scores = [complete_native(raw,w,decor) for w in words]
        assert [x[2] for x in scores]==raw_costs
        print("direct native",decor,scores,flush=True)
    histograms = [result.histogram,model.source.labels.consensus(result.layer_labels)[0]]
    histograms += [model.source.labels.consensus(model.source.labels.nearest_labels(w))[0] for w in competitors]
    for u in (10000,30000,50000000001):
        prices = [price(h,u) for h in histograms]
        if u==10000:
            assert prices[0][1]<Fraction(3,32) and prices[1][1]<Fraction(3,32)<prices[2][0]
        elif u==30000:
            assert prices[0][1]<Fraction(3,32)<prices[1][0]
        else:
            assert prices[0][0]>Fraction(3,32)
        print("all moments and printing tolerance",u,[(round(float(a),10),round(float(b),10)) for a,b in prices],flush=True)
    return result,competitors


def growing_graph(copies,side):
    # Keep original names for the guard cross-links and the cap to be exchanged.
    graph = nx.Graph()
    for i in range(copies):
        graph.add_edges_from((42*i+a,42*i+b) for a,b in forced_odd_triangles().edges)
        graph.remove_edge(42*i+6,42*i+9)
    graph.add_edges_from((42*i+6,42*((i+1)%copies)+9) for i in range(copies))
    graph.remove_nodes_from(range(12,17))
    cap = split_torus(side)
    end = 42*copies
    a,b = next((a,b) for a,b in cap.edges if a//2!=b//2)
    cap.remove_edge(a,b)
    graph.add_edges_from((end+x,end+y) for x,y in cap.edges)
    attachment = end+len(cap)
    graph.add_edges_from(((end+a,attachment),(end+b,attachment),(6,attachment)))
    graph = nx.convert_node_labels_to_integers(graph,ordering="sorted")
    assert len(graph)==42*copies-4+2*side**2
    assert nx.is_connected(graph) and set(dict(graph.degree()).values())=={3}
    return graph


def growing_tests():
    for copies,side in ((2,6),(3,7)):
        graph = growing_graph(copies,side)
        k = len(graph)
        q,triples,_ = cyclic_rows(graph)
        raw,_ = transformed(printed_rows(q,triples),Random(83197+k))
        result = partial_matching_word(raw)
        d = result.deficiency
        assert d==2*copies and result.histogram==(81*k-d,d,0)
        assert literal_score(raw,result.word)==d and literal_score(raw,result.layer_word)==2*d
        fitted,widths = fit_uncovered_colors(result.cells.model,result.packing)
        fitted_word = result.cells.model.old_word(fitted,pay=False)
        assert literal_score(raw,fitted_word)==d
        fitted_hist = result.cells.model.source.labels.consensus(result.cells.model.source.labels.nearest_labels(fitted_word))[0]
        assert fitted_hist==result.histogram
        assert 1200<Fraction(50000*d,k)<1600
        bound = price(result.histogram,50000)
        assert bound[1]<Fraction(3,32)
        print("connected growing raw",copies,side,k,len(raw),d,widths,tuple(map(float,bound)),flush=True)
        if copies==2:
            for decor in (False,True):
                direct = complete_native(raw,result.word,decor)
                assert direct[2]==d
                print("growing direct",decor,direct,flush=True)


def structural_tests(result):
    rng = Random(2519462)
    cells = result.cells
    model = cells.model
    for selected in (result.selected,result.layer_selection,result.packing,set(),set(range(3*model.q))):
        extract_deficiency_bound(result,selected)
    for _ in range(120):
        changed = rng.sample(range(3*model.q),rng.randrange(1,40))
        extract_deficiency_bound(result,result.layer_selection.symmetric_difference(changed))
    # Three good neighbors demand six distinct outgoing ports of a faulty center.
    for center in cells.graph:
        selected = set().union(*(r.triples for (v,_),r in cells.options.items() if v==center))
        for other in cells.graph[center]:
            selected.update(cells.options[cells.mates[other,center]].triples)
        assert extract_deficiency_bound(result,selected)[0]==3
    necessary,sufficient,_ = collision_limits()
    for exponent in (Fraction(4*150,75),Fraction(4*1200,675),Fraction(2*7100,2025)):
        exp_lower = sum(exponent**i/factorial(i) for i in range(21))
        assert 1/exp_lower<necessary
    assert Fraction(2017,2025)**1600>sufficient
    print("fault matchings: 125 selections, 42 three-incoming bad cells; exact collision limits",
          float(necessary),float(sufficient),flush=True)


if __name__=="__main__":
    recovered,others = source_only_42()
    structural_tests(recovered)
    folded_traces(recovered,(others[0],others[-2],others[4],others[-1]))
    growing_tests()
