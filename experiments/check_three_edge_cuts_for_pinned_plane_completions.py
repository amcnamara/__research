"""Independent port tables, pinned-cut decisions, growing grid roots and complete native words."""

from itertools import combinations, permutations
from random import Random

import networkx as nx

from check_regular_completions_on_half_clique_permissions import literal_colorings, perfect_matchings
from check_two_unresolved_edges_in_regular_half_clique_completions import complete_native_word
from plane_four_switch_regular_completions import PlaneCompletions
from prescribed_edges_in_plane_cubic_even_factors import edge, prism_necklace
from regular_completions_on_half_clique_permissions import factor_cycles, half_set_from_color, normalized
from three_edge_cuts_for_pinned_plane_completions import (
    CutTransfer, DODECA_PINS, all_cuts, decision_search, dodeca_layout, dodeca_templates, lift_dodeca,
    split_side, spread_once,
)


def check_word(graph,pins,word):
    assert word.keys()==normalized(graph.edges) and all(word[e]!=2 for e in pins)
    assert all({word[edge(v,w)] for w in graph[v]}=={0,1,2} for v in graph)


def local_table():
    g = nx.dodecahedral_graph()
    es = normalized(g.edges)
    ports = sorted(g[0])
    assert ports == [1,10,19]
    words = list(literal_colorings(g))
    all_m = list(perfect_matchings(g,set(g)))
    assert len(words)==60 and len(all_m)==36
    canonical = [w for w in words if next(w[0,u] for u in ports if w[0,u]!=2)==0]
    through = normalized(((2,3),(4,17),(5,6),(7,8),(9,13),(11,18),(12,16),(14,15)))
    assert {v for e in through for v in e}==set(g)-{0,*ports}
    assert all(through.isdisjoint(p) for p in DODECA_PINS)
    chart = dodeca_templates()
    tables = 0
    for mode,pins in enumerate((*DODECA_PINS,())):
        assert len({v for e in pins for v in e})==2*len(pins)
        for boundary in permutations(range(3)):
            live = [w for w in words if tuple(w[0,u] for u in ports)==boundary
                    and all(w[e]!=2 for e in pins)]
            assert len(live)==(10 if mode==8 else bool(mode>>boundary.index(2)&1))
            assert {tuple(sorted((e,c) for e,c in w.items() if 0 not in e)) for w in live} == {
                tuple(sorted(w.items())) for w in chart.get((mode,boundary),())}
            tables += 1

    allowed = sorted(e for e in es-through if 0 not in e)
    survives = [sum((w[e]!=2)<<j for j,w in enumerate(canonical)) for e in allowed]
    sector = [sum((w[0,u]==2)<<j for j,w in enumerate(canonical)) for u in ports]
    shortest = {}
    trials = 0

    def enumerate_pins(start,taken,live,length):
        nonlocal trials
        trials += 1
        totals = tuple((live&group).bit_count() for group in sector)
        if max(totals)<=1:
            mask = sum(k<<i for i,k in enumerate(totals))
            shortest[mask] = min(length,shortest.get(mask,length))
        for i in range(start,len(allowed)):
            a,b = allowed[i]
            ends = (1<<a)|(1<<b)
            if not ends&taken:
                enumerate_pins(i+1,taken|ends,live&survives[i],length+1)

    enumerate_pins(0,0,(1<<len(canonical))-1,0)
    assert [shortest[j] for j in range(8)] == list(map(len,DODECA_PINS))
    return len(words),len(all_m),tables,trials,list(map(len,DODECA_PINS))


def vertex_sum(first,second):
    g = nx.disjoint_union(first,second)
    a,b = len(first)-1,len(first)
    x,y = sorted(g[a]),sorted(g[b])
    g.remove_nodes_from((a,b))
    g.add_edges_from(zip(x,y,strict=True))
    return nx.convert_node_labels_to_integers(g,ordering="sorted")


def atom_controls():
    rng = Random(393)
    prism = nx.circular_ladder_graph(3)
    pentagon = nx.circular_ladder_graph(5)
    no = normalized(((0,1),(0,4),(1,2),(2,3),(8,9)))
    ref = normalized(pentagon.edges)-normalized((i,i+5) for i in range(5))
    assert no<=ref and nx.is_forest(nx.Graph(no)) and split_side(pentagon,0) is None
    assert not CutTransfer(pentagon).solve(no)
    g_list = [nx.complete_graph(4),nx.cubical_graph(),pentagon,nx.dodecahedral_graph(),
              vertex_sum(prism,nx.cubical_graph()),vertex_sum(pentagon,prism),
              vertex_sum(vertex_sum(prism,prism),nx.complete_graph(4))]
    tested = pieces = shots = legal_cases = 0
    cache = {}

    def independent(graph,banned,reference):
        nonlocal shots
        shots += 1
        assert set(banned)<=reference<=normalized(graph.edges)
        assert all(sum(edge(v,w) in reference for w in graph[v])==2 for v in graph)
        assert split_side(graph,min(graph)) is None
        key = normalized(graph.edges)
        if key not in cache:
            ids = {v:i for i,v in enumerate(sorted(graph))}
            compact = nx.relabel_nodes(graph,ids)
            cache[key] = [frozenset(e for e in key if w[edge(*(ids[a] for a in e))]==2)
                          for w in literal_colorings(compact)]
        return any(not row & banned for row in cache[key])

    for g in g_list:
        edges = sorted(normalized(g.edges))
        words = list(literal_colorings(g))
        all_m = list(perfect_matchings(g,set(g)))
        transfer = CutTransfer(g)
        atoms = [(min(transfer.root),transfer.root),*transfer.parts]
        for cap,part in atoms:
            assert split_side(part,cap) is None
            for cut in combinations(list(part.edges),3):
                if not set(cut[0]).intersection(*cut[1:]):
                    assert nx.is_connected(nx.restricted_view(part,[],cut))
            pieces += 1
        for _ in range(32):
            pins = frozenset(e for e in edges if rng.randrange(4)==0)
            yes = any(all(w[e]!=2 for e in pins) for w in words)
            for solver in (None,independent):
                word = transfer.solve(pins,oracle=solver)
                assert bool(word)==yes
                if yes:
                    check_word(g,pins,word)
            legal_cases += any(not m&pins for m in all_m)
            tested += 1
    return tested,pieces,shots,legal_cases


def masks_or_pins(graph,mask):
    return normalized((v,w) for v in graph for i,w in enumerate(sorted(graph[v])) if not mask[v]>>i&1)


def two_cut_controls():
    rng = Random(7703)
    theta = nx.Graph()
    for j in range(3):
        k = 2+4*j
        theta.add_edges_from((k+a,k+b) for a,b in nx.complete_graph(4).edges if (a,b)!=(0,1))
        theta.add_edges_from(((0,k),(1,k+1)))
    cases = feasible = 0
    for graph in [theta,*(prism_necklace(k)[0] for k in (2,3,4))]:
        assert nx.edge_connectivity(graph)==2
        words = list(literal_colorings(graph))
        for j in range(32):
            reference = rng.choice(words)
            pins = normalized(e for e in graph.edges if rng.randrange(3)==0
                              and (j%2==0 or reference[edge(*e)]!=2))
            exact = any(all(w[e]!=2 for e in pins) for w in words)
            answer = all_cuts(graph,pins)
            assert bool(answer)==exact
            if answer:
                check_word(graph,pins,answer)
                feasible += 1
            cases += 1
    return cases,feasible


def cube_and_prism():
    rng = Random(80291)
    inputs = lifts = pieces = 0
    for root in (nx.complete_graph(4),nx.circular_ladder_graph(3),nx.cubical_graph()):
        colors = list(literal_colorings(root))
        for j in range(35):
            base = rng.choice(colors)
            masks = {v:rng.randrange(8) for v in root}
            if j%2:
                for v in root:
                    masks[v] |= 1<<next(i for i,u in enumerate(sorted(root[v])) if base[edge(v,u)]==2)
            h,pins,reference,patches,joins = dodeca_layout(root,masks)
            rings = factor_cycles(len(h),reference)
            assert pins<=reference and len({v for e in pins for v in e})==2*len(pins)
            assert sorted(map(len,rings))==sorted([8,11]*len(root))
            assert nx.is_connected(h) and nx.check_planarity(h)[0] and nx.girth(h)==5
            banned = masks_or_pins(root,masks)
            want = [w for w in colors if all(w[e]!=2 for e in banned)]
            for w in want:
                full = lift_dodeca(root,masks,joins,w)
                check_word(h,pins,full)
                assert {e:full[f] for e,f in joins.items()}==w
                lifts += 1
            if j<4:
                transfer = CutTransfer(h,patches if j%2 else None)
                word = transfer.solve(pins)
                assert bool(word)==bool(want)
                if word:
                    check_word(h,pins,word)
                pieces += len(transfer.parts)+1
            inputs += 1
    return inputs,lifts,pieces


def grid_controls():
    roots = words = block_count = restrictions = 0
    for size in (2,4,7,13):
        grid = nx.grid_2d_graph(size+1,size+1)
        graphic = PlaneCompletions.from_simple(grid)
        root = nx.Graph()
        root.add_edges_from(graphic.optional)
        wires = normalized((2*d+1,2*w) for d,w in graphic.successor.items())
        root.add_edges_from(wires)
        assert nx.is_bipartite(root) and all(deg==3 for _,deg in root.degree)
        if size<=4:
            assert split_side(root,0) is None
        # Force all linking wires. Every square chooses one of two matchings.
        masks = {v:sum((edge(v,w) not in wires)<<i for i,w in enumerate(sorted(root[v]))) for v in root}
        root_word = decision_search(root,wires)
        h,pins,reference,patches,joins = dodeca_layout(root,masks)
        expanded = lift_dodeca(root,masks,joins,root_word)
        check_word(h,pins,expanded)
        assert pins<=reference and {e:expanded[f] for e,f in joins.items()}==root_word
        if size==2:
            word = CutTransfer(h,patches).solve(pins)
            check_word(h,pins,word)
            # Compare direct sums over all 4096 legal modes with the subset Tutte formula.
            total = 0
            for mask in range(1<<graphic.m):
                factor = wires|normalized((a,bb[i^(mask>>e&1)]) for e,(aa,bb) in graphic.switches.items()
                                          for i,a in enumerate(aa))
                rings = factor_cycles(len(root),factor)
                assert all(len(r)%2==0 for r in rings)
                count = 2**len(rings)
                assert len(rings)==2*graphic.components(mask)-len(grid)+mask.bit_count()
                total += count
                restrictions += 1
            assert total>1<<graphic.m
        roots += 1
        words += len(expanded)
        block_count += len(root)
    return roots,block_count,words,restrictions


def distances_and_native():
    rng = Random(309)
    root = nx.complete_graph(4)
    masks = dict.fromkeys(root,7)
    graph,pins,reference,_,joins = dodeca_layout(root,masks)
    base = next(literal_colorings(root))
    word = lift_dodeca(root,masks,joins,base)
    factor,half = half_set_from_color(graph,word)
    physical,rows = complete_native_word(len(graph),half,factor)
    bits = len(physical)-1
    rings = factor_cycles(len(graph),reference)
    half = set()
    odd = 0
    for r in rings:
        if len(r)%2:
            half.update(r[odd%2::2])
            odd += 1
        else:
            half.update(r[::2])
    assert len(half)==len(graph)//2 and sum(a in half and b in half for a,b in reference)==2
    second,same = complete_native_word(len(graph),half,reference,2)
    assert same==rows and len(second)==len(physical)
    sampled_distances = images = 0
    for _ in range(2):
        expanded,marked,legal,_,mapping = spread_once(graph,pins,reference)
        assert marked<=legal and all(len(r)%2==0 for r in factor_cycles(len(graph),factor))
        choices = list(combinations(sorted(pins),2))
        old_line = nx.relabel_nodes(nx.line_graph(graph),lambda e:edge(*e))
        new_line = nx.relabel_nodes(nx.line_graph(expanded),lambda e:edge(*e))
        for a,b in rng.sample(choices,12):
            assert nx.shortest_path_length(new_line,mapping[a],mapping[b])==4*nx.shortest_path_length(old_line,a,b)
            sampled_distances += 1
        lifted = lift_dodeca(graph,dict.fromkeys(graph,7),mapping,word,bare=True,rng=rng)
        check_word(expanded,marked,lifted)
        assert {e:lifted[f] for e,f in mapping.items()}==word
        assert sum(len(r)%2 for r in factor_cycles(len(expanded),legal))==len(root)
        images += len(lifted)
        graph,pins,reference,word = expanded,marked,legal,lifted
        factor,_ = half_set_from_color(graph,word)
    return bits,2*rows,sampled_distances,images


if __name__=="__main__":
    print("dodecahedron colorings, ordinary matchings, boundary tables, disjoint pin subsets, minima",local_table())
    print("partial decisions, independently irreducible pieces, legal oracle calls and references",atom_controls())
    print("two-cut decisions, successful full colorings including parallel caps",two_cut_controls())
    print("compiled inputs, complete lifts, pieces in automatic and supplied schedules",cube_and_prism())
    print("grid roots, marked pieces, expanded color values, exact square modes",grid_controls())
    print("physical bits per word, grouped rows on both words, stretched distances and lifted colors",
          distances_and_native())
