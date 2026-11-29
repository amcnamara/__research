"""Independently color ordinary graphs, check the orientable embeddings, and score native lifts."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from random import Random

import networkx as nx
import z3

from check_four_cycle_precolorings_with_constant_permission_pins import sources, vertex_extensions
from check_prescribed_edges_in_plane_cubic_even_factors import bridge_control
from check_regular_completions_on_half_clique_permissions import literal_colorings
from four_cycle_precolorings_with_constant_permission_pins import PrecoloringCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from prescribed_edges_in_plane_cubic_even_factors import PlanePins, edge, separated_prisms
from regular_completions_on_half_clique_permissions import color_from_half_set
from surface_four_color_queries_for_pinned_plane_completions import (
    PaletteGraph, cases, coloring_to_native, genus, quadrilateral_case)


def ordinary_words(graph,preassigned=None):
    chosen = {} if preassigned is None else dict(preassigned)
    def search():
        if len(chosen)==len(graph):
            yield chosen.copy()
            return
        options = {v:set(range(4))-{chosen[w] for w in graph[v] if w in chosen}
                   for v in graph if v not in chosen}
        v = min(options,key=lambda w:(len(options[w]),-graph.degree(w),w))
        for c in sorted(options[v]):
            chosen[v] = c
            yield from search()
            del chosen[v]
    if not any(a in chosen and b in chosen and chosen[a]==chosen[b] for a,b in graph.edges):
        yield from search()


def z3_coloring(graph):
    solver = z3.Solver()
    sites = {v:z3.BitVec("v"+str(v),2) for v in graph}
    solver.add(*(sites[a]!=sites[b] for a,b in graph.edges))
    if solver.check()!=z3.sat:
        return None
    model = solver.model()
    return {v:model.eval(x,model_completion=True).as_long() for v,x in sites.items()}


def independent_genus(rotation):
    # Glue oriented vertex boundaries to edge ribbons. The cycles of the dart
    # permutation count the boundary components of their regular neighborhood.
    darts = tuple((v,w) for v,row in rotation.items() for w in row)
    orbit = nx.Graph()
    orbit.add_nodes_from(darts)
    for u,v in darts:
        row = rotation[v]
        orbit.add_edge((u,v),(v,row[(row.index(u)-1)%len(row)]))
    edges = len(darts)//2
    assert sum(map(len,rotation.values()))==2*nx.from_dict_of_lists(rotation).number_of_edges()
    faces = nx.number_connected_components(orbit) if darts else 1
    chi = len(rotation)-edges+faces
    assert chi%2==0 and chi<=2
    return (2-chi)//2


def endpoint_and_rim():
    check = Counter()
    for a,b,x,y in product(range(4),repeat=4):
        if a!=b and x!=y:
            modes = (a==x and b==y,a==y and b==x,len({a,b,x,y})==4)
            assert sum(modes)==int(a^b==x^y)
            check["ordered edge pairs"] += 1
    for name,src in sources():
        for pre in product(range(4),repeat=4):
            if any(pre[i]==pre[(i+1)%4] for i in range(4)):
                continue
            target = sum(1 for _ in vertex_extensions(src,pre))
            case = quadrilateral_case(src,pre)
            count = 0
            if case is not None:
                g = independent_genus(case.rotation)
                assert g==genus(case.rotation)<=1
                if name=="wheel" and len(set(pre))==4:
                    assert nx.is_isomorphic(case.graph,nx.complete_graph(5)) and g==1
                for w in ordinary_words(case.graph):
                    face = dict(zip(sorted(src.vertices),case.faces(w),strict=True))
                    translation = dict(zip((face[v] for v in src.outer),pre,strict=True))
                    for a,b in zip(sorted(set(range(4))-set(translation)),
                                   sorted(set(range(4))-set(translation.values())),strict=True):
                        translation[a] = b
                    restored = {v:translation[c] for v,c in face.items()}
                    assert tuple(restored[v] for v in src.outer)==pre
                    assert all(restored[a]!=restored[b] for a,b in src.edges)
                    count += 1
            assert count==factorial(4)//factorial(4-len(set(pre)))*target
            check["quadrilateral decisions"] += 1
            check["ordinary rim words"] += count
    print("two dual edges and one precolored face",dict(check))


def mask_controls():
    rng = Random(240813)
    stats = Counter()
    for graph in (nx.complete_graph(4),nx.circular_ladder_graph(3),nx.cubical_graph()):
        plane = PlanePins(graph)
        edges = sorted(plane.dual)
        native = list(literal_colorings(graph))
        prescriptions = [(),(edges[0],),tuple(edges[:2]),*combinations(edges,3)]
        prescriptions += [tuple(sorted(rng.sample(edges,4))) for _ in range(10)]
        for pins in prescriptions:
            truth = [w for w in native if all(w[e]!=2 for e in pins)]
            k = len(pins)
            amounts = []
            for uniform in ((False,True) if k>=2 else (False,)):
                count = 0
                queries = list(cases(plane,pins,uniform))
                h = max(0,k-(1 if uniform else 2))
                assert len(queries)==((1<<(k-1))-1 if k>=2 and not uniform else 1)*3**h
                for groups,modes,case in queries:
                    stats["syntactic disjuncts"] += 1
                    if case is None:
                        continue
                    g = independent_genus(case.rotation)
                    assert g==genus(case.rotation)<=h
                    stats["ordinary surface graphs"] += 1
                    for w in ordinary_words(case.graph):
                        faces = case.faces(w)
                        diff = {e:faces[a]^faces[b] for e,(a,b) in plane.dual.items()}
                        assert all(len({diff[e] for e in group})<=1 for group in groups)
                        color,f,half = coloring_to_native(plane,pins,faces)
                        assert set(pins)<=f and color_from_half_set(graph,f,half)==color
                        stats["returned physical colorings"] += 1
                        count += 1
                assert count%4==0
                amounts.append(count//4)
            if k>=2:
                s = (1<<(k-1))-1
                assert (amounts[0]-(s-2)*amounts[1])==3*len(truth)
            elif k==1:
                assert 2*amounts[0]==3*len(truth)
            else:
                assert amounts[0]==len(truth)
            assert bool(amounts[0])==bool(truth)
            palette = PaletteGraph(plane,pins)
            assert independent_genus(palette.case.rotation)==genus(palette.case.rotation)<=2*k
            anchored = list(ordinary_words(palette.graph,dict(zip(palette.anchors,range(4),strict=True))))
            assert len(anchored)==len(truth)
            for w in anchored:
                color,_,_ = palette.decode(w)
                assert palette.lift(color)==w
            if truth:
                for perm in permutations(range(4)):
                    old = truth[0]
                    w = palette.lift(old,perm)
                    assert palette.decode(w)[0]==old
                    stats["palette permutations"] += 1
            stats["pin sets"] += 1
            stats["feasible pin sets"] += bool(truth)
    bridge = PlanePins(bridge_control())
    assert bridge.legal(()) is not None and not list(cases(bridge,()))
    print("mask decisions, exact multiplicities and surface certificates",dict(stats))


def solver_and_native():
    stats = Counter()
    wheel = dict(sources())["wheel"]
    for pre in ((0,1,2,3),(0,1,0,2),(0,1,0,1)):
        src = PrecoloringCompletion(wheel,pre)
        plane = PlanePins(src.graph)
        want = bool(list(vertex_extensions(wheel,pre)))
        assert src.pins<=src.reference
        found = False
        for _,_,c in cases(plane,src.pins):
            if c is None:
                continue
            w = z3_coloring(c.graph)
            assert independent_genus(c.rotation)<=len(src.pins)-2
            stats["SMT ordinary decisions"] += 1
            if w is None:
                if any(len(clique)>=5 for clique in nx.find_cliques(c.graph)):
                    stats["explicit five-clique obstructions"] += 1
                continue
            face = c.faces(w)
            color,f,half = coloring_to_native(plane,src.pins,face)
            original,_ = src.decode(color)
            assert tuple(original[v] for v in wheel.outer)==pre
            if not found:
                bits,rows,loss = packed_native_word(len(src.graph),half,f)
                assert not loss and bits.sites>len(src.graph)
                stats["physical witness rows"] += rows
            found = True
        assert want==found
    for depth in (1,3,4):
        graph,matching,yes,no = separated_prisms(depth)
        plane = PlanePins(graph)
        for pins,want in ((yes,True),(no,False)):
            assert pins.isdisjoint(matching) and len(pins)==3
            output = PaletteGraph(plane,pins)
            w = z3_coloring(output.graph)
            assert (w is not None)==want
            stats["SMT ordinary decisions"] += 1
            if w is not None:
                colors,f,half = output.decode(w)
                assert color_from_half_set(graph,f,half)==colors
                _,rows,loss = packed_native_word(len(graph),half,f)
                assert loss==0
                stats["physical witness rows"] += rows
    print("nontrivial toroidal decisions and complete native words",dict(stats))


def minor_certificates():
    for k in (3,4,5,9,16,32,64):
        g = nx.circular_ladder_graph(2*k)
        p = PlanePins(g)
        pins = [(2*i,2*i+1) for i in range(k)]
        palette = PaletteGraph(p,pins)
        ordinary = set(range(len(p.faces)))
        assert nx.is_connected(palette.graph.subgraph(ordinary))
        others = palette.anchors[2:]
        tips = [u for u,x,y,group in palette.helpers if group==(0,1)]
        assert len(tips)==k and all(set(others)<=set(palette.graph[u]) for u in tips)
        assert all(set(palette.graph[u])&ordinary for u in tips)
        lower = (k+1)//4
        upper = independent_genus(palette.case.rotation)
        assert lower<=upper<=2*k
        print("K3,k minor, lower and displayed genus",k,lower,upper,len(palette.graph))


if __name__=="__main__":
    endpoint_and_rim()
    mask_controls()
    solver_and_native()
    minor_certificates()
