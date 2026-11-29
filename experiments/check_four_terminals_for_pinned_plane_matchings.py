"""Independent Tait SAT encodings, literal packed words and both planar source reductions."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx
import numpy as np
import z3

from check_two_unresolved_edges_in_regular_half_clique_completions import complete_native_word
from disjoint_switches_for_almost_regular_half_clique import addressed_edge_panel, addressed_permission
from four_terminals_for_pinned_plane_matchings import (
    CubicOccurrenceCompletion, DODECA_BANS, DODECA_PORTS, FourOccurrenceCompletion, FourPole,
    cell, edge, equality_gate, equality_regions, gate_word, paired_variable, paired_word)
from packed_words_on_fixed_half_clique_permissions import literal_loss, packed_native_word
from regular_completions_on_half_clique_permissions import (
    color_from_half_set, factor_cycles, half_set_from_color, normalized)
from three_edge_cuts_for_pinned_plane_completions import dodeca_layout, lift_dodeca


class IndependentColoring:
    """One exact-one constraint at each color/vertex and at each internal or dangling edge."""

    def __init__(self,graph,pins,ports=()):
        self.edges = sorted(normalized(graph.edges))
        self.word = {}
        self.solver = z3.Solver()
        incident = {v:[] for v in graph}
        for i,(a,b) in enumerate(self.edges):
            incident[a].append(i)
            incident[b].append(i)
        for i,v in enumerate(ports,len(self.edges)):
            incident[v].append(i)
        keys = [tuple(z3.Bool(f"edge_{i}_{c}") for c in range(3))
                for i in range(len(self.edges)+len(ports))]
        self.keys = keys
        self.edge_keys = dict(zip(self.edges,keys))
        for row in keys:
            self.solver.add(z3.PbEq([(x,1) for x in row],1))
        for row in incident.values():
            assert len(row)==3
            for c in range(3):
                self.solver.add(z3.PbEq([(keys[i][c],1) for i in row],1))
        self.solver.add(*(z3.Not(self.edge_keys[e][2]) for e in pins))

    def colors(self):
        model = self.solver.model()
        return tuple(next(c for c,b in enumerate(row) if z3.is_true(model[b])) for row in self.keys)

    def all_boundaries(self):
        hist = Counter()
        while True:
            answer = self.solver.check()
            if answer==z3.unsat:
                return hist
            assert answer==z3.sat
            colors = self.colors()
            hist[colors[len(self.edges):]] += 1
            self.solver.add(z3.Or([z3.Not(row[c]) for row,c in zip(self.keys,colors,strict=True)]))


def check_word(graph,ports,pins,boundary,word):
    assert word.keys()==normalized(graph.edges)
    assert all(word[e]!=2 for e in pins)
    for v in graph:
        local = [word[edge(v,u)] for u in graph[v]]
        local.extend(c for p,c in zip(ports,boundary,strict=True) if p==v)
        assert sorted(local)==[0,1,2]


def disks():
    rng = Random(462)
    square = FourPole(nx.cycle_graph(4),range(4))
    def occupancy(table):
        return sorted({sum((c==2)<<i for i,c in enumerate(row)) for row in table})
    assert occupancy(square.table(square.selector(())))==[0,3,6,9,12,15]
    piece,local = cell()
    masks = Counter(tuple(sorted(m)) for _,m in equality_regions(piece))
    assert masks=={(0,6,9,15):6,(0,6,15):2,(0,9,15):2}
    assert len(piece.table(piece.selector(())))==21
    words = {tuple(map(int,s)):1 for s in ("0011","1100","1010","0101","2002","2112")}
    words[(2,)*4] = 4
    assert {r:len(v) for r,v in local.items()}==words
    assert IndependentColoring(piece.graph,DODECA_BANS,DODECA_PORTS).all_boundaries()==words
    totals = [sum(words.values())]
    for stages in (2,3):
        g,p,pins = equality_gate(stages)
        expected = {(a,b,b^(stages%2),a^(stages%2)):1 for a,b in product(range(2),repeat=2)}
        expected[(2,)*4] = 4**stages
        assert IndependentColoring(g,pins,p).all_boundaries()==expected
        for row in expected:
            check_word(g,p,pins,row,gate_word(row,rng,stages=stages))
        totals.append(sum(expected.values()))
    g,p,pins = paired_variable()
    expected = {(a,a,b,b,c,c):1 for a,b,c in product(range(2),repeat=3)}
    expected[(2,)*6] = 256
    assert IndependentColoring(g,pins,p).all_boundaries()==expected
    for row in expected:
        check_word(g,p,pins,row,paired_word(row,rng))
    totals.append(sum(expected.values()))
    # The claw may receive three independent colors, one per two-edge bundle.
    passing = 0
    for a,b,c in product(range(3),repeat=3):
        legal = [p for p in product(range(3),repeat=3) if len(set(p))==3 and
                 all(len(set(t))==3 for t in ((a,c,p[0]),(a,b,p[1]),(b,c,p[2])))]
        assert len(legal)==int(len({a,b,c})==3)
        passing += len(legal)
    print("complete SAT coloring tables",totals,"primitive protected pairs",masks.total(),"claw phases",passing)


def prism_source(r):
    g = nx.circular_ladder_graph(r)
    label = nx.bipartite.color(g)
    variables = {v:i for i,v in enumerate(sorted(v for v in g if label[v]))}
    return tuple(tuple(sorted(variables[w] for w in g[v])) for v in sorted(g) if not label[v])


CUBIC_NO = ((0,1,6),(0,1,11),(0,6,7),(1,6,7),(2,5,10),(2,5,11),
            (2,7,8),(3,4,5),(3,4,9),(3,8,11),(4,9,10),(8,9,10))
FOUR_NO = ((0,2,5),(0,2,8),(0,3,4),(0,3,5),(1,3,4),(1,3,5),(1,4,17),(1,13,15),
           (2,5,10),(2,7,10),(4,6,8),(6,8,11),(6,11,12),(6,12,17),(7,8,11),(7,9,10),
           (7,9,11),(9,10,15),(9,15,16),(12,14,16),(12,14,17),(13,14,16),(13,14,17),(13,15,16))


def exact_solutions(rows,arity):
    sites = max(max(row) for row in rows)+1
    if len(rows)%arity:
        return []
    return [set(p) for p in combinations(range(sites),len(rows)//arity)
            if all(sum(v in p for v in row)==1 for row in rows)]


def decisions():
    rng = Random(708)
    cubic = prism_source(6)
    joined = cubic+tuple(tuple(v+6 for v in row) for row in cubic)
    mixed = cubic+tuple(tuple(v+6 for v in row) for row in CUBIC_NO)
    octa = tuple(product((0,1),(2,3),(4,5)))
    tests = ((CubicOccurrenceCompletion,cubic,3),(CubicOccurrenceCompletion,CUBIC_NO,0),
             (CubicOccurrenceCompletion,joined,9),(CubicOccurrenceCompletion,mixed,0),
             (FourOccurrenceCompletion,octa,3),(FourOccurrenceCompletion,FOUR_NO,0))
    native_controls = []
    total_lifts = 0
    for constructor,rows,size in tests:
        source = constructor(rows)
        g = source.graph
        assert nx.is_connected(g) and nx.check_planarity(g)[0] and not list(nx.bridges(g))
        assert set(d for _,d in g.degree())=={3}
        answers = exact_solutions(rows,3 if constructor is CubicOccurrenceCompletion else 4)
        assert len(answers)==size
        solver = IndependentColoring(g,source.pins)
        status = solver.solver.check()
        assert status==(z3.sat if answers else z3.unsat)
        if answers:
            decoded = source.decode(dict(zip(solver.edges,solver.colors(),strict=True)))
            assert decoded in answers
        for solution in answers:
            for _ in range(3):
                word = source.lift(solution,rng)
                assert source.decode(word)==solution
                factor,half = half_set_from_color(g,word)
                assert source.pins<=factor and color_from_half_set(g,factor,half)==word
                total_lifts += 1
        if rows==cubic or rows==octa:
            if rows==octa:
                cycles = [nx.number_connected_components(source.phase_graph(s)) for s in answers]
                assert sorted(cycles)==[1,1,4]
            word = source.lift(answers[0],rng)
            native_controls.append((source,word))
        print("global physical SAT",constructor.__name__,len(g),len(answers),status)
    print("complete graph lifts",total_lifts)
    return native_controls


def native(checks):
    fields = 0
    for n in (4,6,8,10):
        factor = normalized((v,(v+1)%n) for v in range(n))
        for chosen in (set(range(0,n,2)),set()):
            word,rows,loss = packed_native_word(n,chosen,factor)
            assert loss==(0 if chosen else 12)
            explicit,total = complete_native_word(n,chosen,factor,loss)
            assert rows==total and len(explicit)==word.sites+1
            assert np.array_equal(explicit,np.fromiter((word[i] for i in range(len(explicit))),np.uint8))
            fields += len(explicit)
    print("independent packed and original word coordinates",fields)
    for source,colors in checks:
        g,pins = source.graph,source.pins
        factor,half = half_set_from_color(g,colors)
        w,rows,loss = packed_native_word(len(g),half,factor)
        assert loss==0 and pins<=factor
        print("complete perfect numbered word",len(g),w.sites,rows)
        if not isinstance(source,CubicOccurrenceCompletion):
            continue
        masks = {v:sum((edge(v,b) not in pins)<<i for i,b in enumerate(sorted(g[v]))) for v in g}
        out,marked,ref,_,joins = dodeca_layout(g,masks)
        assert marked<=ref and 2*len(marked)==len({v for e in marked for v in e})
        assert Counter(map(len,factor_cycles(len(out),ref)))=={8:len(g),11:len(g)}
        expanded = lift_dodeca(g,masks,joins,colors)
        factor,half = half_set_from_color(out,expanded)
        assert marked<=factor and color_from_half_set(out,factor,half)==expanded
        n = len(out)
        printed = 0
        for a,b in sorted(marked)[::47]:
            j = a*(2*n-a-1)//2+b-a-1
            for row,copy,window in product(range(3),range(6),range(6)):
                _,clauses,assignment = addressed_edge_panel(j,int(a in half),int(b in half),row,copy,window)
                assert literal_loss(clauses,assignment)==0
                printed += len(clauses)
            _,clauses,assignment = addressed_permission(n,j,False,a in half and b in half)
            assert literal_loss(clauses,assignment)==0
            printed += len(clauses)
        print("separated-pin extension",n,len(marked),"addressed native rows",printed)


if __name__=="__main__":
    disks()
    native(decisions())
