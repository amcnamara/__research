"""Verify the precoloring transfer on primal vertex assignments and physical cubic words."""

from collections import Counter
from itertools import combinations, product

import networkx as nx

from check_four_terminals_for_pinned_plane_matchings import IndependentColoring
from disjoint_switches_for_almost_regular_half_clique import addressed_edge_panel, addressed_permission
from four_cycle_precolorings_with_constant_permission_pins import (
    PrecoloringCompletion, TriangulatedDisk, compile_precoloring, pattern)
from four_terminals_for_pinned_plane_matchings import FourPole, edge
from packed_words_on_fixed_half_clique_permissions import literal_loss, packed_native_word
from planar_four_terminal_coloring_relations import primitives
from prescribed_edges_in_plane_cubic_even_factors import PlanePins
from regular_completions_on_half_clique_permissions import (
    color_from_half_set, factor_cycles, half_set_from_color)
from three_edge_cuts_for_pinned_plane_completions import lift_dodeca, spread_once


def punctured_dual(cubic,a=0,b=1):
    plane = PlanePins(cubic)
    labels = {v:tuple(sorted({c for w in cubic[v] for c in plane.dual[edge(v,w)]})) for v in cubic}
    shared = sorted(set(labels[a])&set(labels[b]))
    left, = set(labels[a])-set(shared)
    right, = set(labels[b])-set(shared)
    outer = (left,shared[0],right,shared[1])
    triangles = [row for v,row in labels.items() if v not in (a,b)]
    return triangles,outer


def subdivide(rows,times):
    rows = list(rows)
    fresh = max(v for row in rows for v in row)+1
    for i in range(times):
        a,b,c = rows.pop(i%len(rows))
        rows.extend(((a,b,fresh),(b,c,fresh),(c,a,fresh)))
        fresh += 1
    return rows


def vertex_extensions(source,precolor):
    chosen = dict(zip(source.outer,precolor,strict=True))
    if any(a in chosen and b in chosen and chosen[a]==chosen[b] for a,b in source.edges):
        return
    def visit():
        if len(chosen)==len(source.vertices):
            yield chosen.copy()
            return
        options = {}
        for v in source.vertices-chosen.keys():
            used = {chosen[w] for _,w in source.adjacency[v] if w in chosen}
            options[v] = set(range(4))-used
        v = min(options,key=lambda x:(len(options[x]),-len(source.adjacency[x]),x))
        for c in sorted(options[v]):
            chosen[v] = c
            yield from visit()
            del chosen[v]
    yield from visit()


def small_pin_bounds():
    counts = Counter()
    no_terminal_match = nx.complete_graph(4)
    no_terminal_match.remove_edge(0,1)
    no_terminal_match.add_edges_from(((0,4),(1,5)))
    control = FourPole(no_terminal_match,(4,4,5,5))
    active = control.table(control.selector(((0,2),(1,2))))
    assert active and all(2 not in word for word in active)
    for p in primitives().values():
        leaf = max(p.graph)+1
        for allowed in range(1<<len(p.edges)):
            pins = p.pins(allowed)
            table = p.table(allowed)
            types = {pattern(w) for w in table}
            masks = {tuple(c==2 for c in w) for w in table}
            if len(types)==1:
                counts["isolated palette orbits"] += 1
                t, = types
                assert len(pins)>=(4 if len(set(t))==1 else 3)
            if len(pins)<=3:
                # The two unpinned source disks have all paired orbits in
                # common; only the second admits an all-equal boundary.
                assert bool(types)==any(len(set(t))>1 for t in types)
                counts["three-pin closure comparisons"] += 1
            if len(masks)!=1:
                continue
            single, = masks
            assert len(pins)>=(4+sum(single))//2
            for m,rows in p.rows.items():
                if m&~allowed:
                    continue
                for boundary,inner in rows:
                    word = dict(zip(p.edges,inner,strict=True))
                    word.update({edge(v,leaf+i):boundary[i] for i,v in enumerate(p.ports)})
                    hit = set()
                    for active in (0,1):
                        paths = nx.Graph(e for e,c in word.items() if c in (2,active))
                        for vertices in nx.connected_components(paths):
                            if not any(v>=leaf for v in vertices):
                                continue
                            marked = [e for e in pins if e[0] in vertices and word[e]==active]
                            assert marked
                            hit.add(min(marked))
                            counts["alternating paths"] += 1
                    assert len(hit)==(4+sum(single))//2
                    counts["singleton-mask words"] += 1
    print("pin lower bounds",dict(counts))


def sources():
    wheel = TriangulatedDisk.from_triangles([(v,(v+1)%4,4) for v in range(4)],range(4))
    diagonal = TriangulatedDisk.from_triangles(((0,1,2),(0,2,3)),range(4))
    repeated = TriangulatedDisk(
        ((0,1),(1,2),(2,3),(3,0),(0,2),(0,2),(0,4),(2,4)),
        ((0,1,4),(2,3,5),(4,6,7),(5,6,7)),tuple((i,i) for i in range(4)))
    rim,outer = punctured_dual(nx.circular_ladder_graph(5))
    dodeca,exterior = punctured_dual(nx.dodecahedral_graph())
    return [("diagonal",diagonal),("wheel",wheel),("parallel",repeated),
            ("rim",TriangulatedDisk.from_triangles(subdivide(rim,5),outer)),
            ("dodeca",TriangulatedDisk.from_triangles(dodeca,exterior))]


def recovered_words():
    stats = Counter()
    profiles = {}
    examples = {}
    for name,source in sources():
        orbit_counts = {}
        for precolor in product(range(4),repeat=4):
            delta = tuple(precolor[i]^precolor[(i+1)%4] for i in range(4))
            if 0 in delta:
                continue
            t = pattern(delta)
            target = PrecoloringCompletion(source,precolor)
            assignments = list(vertex_extensions(source,precolor))
            g = target.graph
            assert set(dict(g.degree()).values())=={3} and nx.is_connected(g)
            assert target.pins<=target.reference and len({v for e in target.pins for v in e})==2*len(target.pins)
            assert set(map(len,factor_cycles(len(g),target.reference)))=={3}
            assert len(target.pins)==(4 if len(set(delta))==1 else 3)
            if t not in orbit_counts:
                assert nx.check_planarity(g)[0]
                solver = IndependentColoring(g,target.pins)
                native = solver.all_boundaries().get((),0)
                assert native==2*len(assignments)
                orbit_counts[t] = len(assignments)
                stats["complete physical colorings enumerated"] += native
                stats["complete graph decisions"] += 1
            assert orbit_counts[t]==len(assignments)
            stats["specified precolors"] += 1
            stats["YES" if assignments else "NO"] += 1
            for assignment in assignments:
                words = []
                for digit in range(2):
                    word = target.lift(assignment,digit)
                    assert target.decode(word)==(assignment,digit)
                    factor,half = half_set_from_color(g,word)
                    assert target.pins<=factor and color_from_half_set(g,factor,half)==word
                    words.append(tuple(word[e] for e in target.joins))
                    examples.setdefault(t,(target,factor,half,word))
                    stats["decoded complete words"] += 1
                assert words[0]!=words[1]
        A,B,C,D = (orbit_counts[t] for t in ((0,0,0,0),(0,0,1,1),(0,1,0,1),(0,1,1,0)))
        assert A==B+D-C
        profiles[name] = A,B,C,D
    assert profiles["rim"][0]==0 and all(profiles["rim"][1:])
    assert all(profiles["dodeca"])
    # The version with parallel primal and dual pairs has the same two-color extension count.
    assert profiles["parallel"]==tuple(2*x for x in profiles["diagonal"])
    for t,(obj,factor,half,_) in examples.items():
        word,rows,loss = packed_native_word(len(obj.graph),half,factor)
        assert loss==0
        stats["native bits"] += word.sites
        stats["perfect native rows"] += rows
    missed = sources()[1][1]
    trivial = compile_precoloring(missed.edges,missed.triangles,missed.boundary,(0,0,1,2))
    looped = compile_precoloring([*missed.edges,(4,4)],missed.triangles,missed.boundary,(0,1,2,1))
    for obj in (trivial,looped):
        assert IndependentColoring(obj.graph,obj.pins).all_boundaries()=={}
        _,rows,loss = packed_native_word(len(obj.graph),set(),obj.reference)
        assert loss==12 and obj.pins<=obj.reference
        stats["NO reference rows"] += rows
    print("primal orbit counts (A,B,C,D)",profiles)
    print("complete precoloring transfers",dict(stats))
    return examples


def distant(obj,factor,half,colors):
    graph = obj.graph
    expanded,marked,reference,_,joins = spread_once(graph,obj.pins,obj.reference)
    word = lift_dodeca(graph,dict.fromkeys(graph,7),joins,colors,bare=True)
    ef,eh = half_set_from_color(expanded,word)
    assert marked<=reference and marked<=ef and len(marked)==len(obj.pins)
    assert {e for e in joins if joins[e] in marked}==obj.pins
    assert color_from_half_set(expanded,ef,eh)==word
    factor_cycles(len(expanded),reference)
    line = nx.line_graph(expanded)
    actual = {(min(a,b),max(a,b)):(a,b) for a,b in line}
    min_distance = min(nx.shortest_path_length(line,actual[e],actual[f]) for e,f in combinations(marked,2))
    assert min_distance>=4
    # Read all four marked positions and internal examples from the original permission printer.
    scored = 0
    for a,b in sorted(marked|set(list(sorted(ef))[::157])):
        n = len(expanded)
        j = a*(2*n-a-1)//2+b-a-1
        for row,copy,window in product(range(3),range(6),range(6)):
            _,clauses,values = addressed_edge_panel(j,int(a in eh),int(b in eh),row,copy,window)
            assert literal_loss(clauses,values)==0
            scored += len(clauses)
        _,clauses,values = addressed_permission(n,j,(a,b) not in ef,a in eh and b in eh)
        assert literal_loss(clauses,values)==0
        scored += len(clauses)
    print("girth-five transfer",len(expanded),len(marked),min_distance,scored)


def caps_below_threshold():
    rim,ro = punctured_dual(nx.circular_ladder_graph(5))
    cub,co = punctured_dual(nx.cubical_graph())
    wheel = [(i,(i+1)%4,4) for i in range(4)]
    cases = ((rim,ro,4),(cub,co,3),(cub,co[1:]+co[:1],3),(wheel,tuple(range(4)),3))
    words = ((0,1,0,1),(0,1,0,2),(0,1,2,3),(0,1,2,1))
    examples = {}
    for faces,outer,budget in cases:
        source = TriangulatedDisk.from_triangles(subdivide(faces,(18-len(faces))//2),outer)
        assert len(source.triangles)==18
        present = tuple(bool(next(vertex_extensions(source,w),None)) for w in words)
        assert present.count(False)==1
        examples[present.index(False)] = budget
    assert examples=={0:4,1:3,2:3,3:3}
    comparisons = 0
    for p in primitives().values():
        for mask in range(1<<len(p.edges)):
            pins = len(p.edges)-mask.bit_count()
            if pins>3:
                continue
            types = {pattern(w) for w in p.table(mask)}
            for i,w in enumerate(words):
                if pins<examples[i]:
                    key = pattern(tuple(w[j]^w[(j+1)%4] for j in range(4)))
                    assert bool(types)==bool(types-{key})
                    comparisons += 1
    print("equal-sized cores missing each single partition; low-pin cap comparisons",comparisons)


if __name__=="__main__":
    small_pin_bounds()
    caps_below_threshold()
    examples = recovered_words()
    distant(*examples[(0,0,0,0)])
