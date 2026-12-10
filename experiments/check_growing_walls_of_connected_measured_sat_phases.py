"""Build growing connected relay footprints and audit every gate and congestion on the cubic host."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import tune_additive_cutoff
from check_direction_basis_choices_on_original_planar_sat_words import respects
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from connected_measured_phases_on_native_planar_sat_bundles import ConnectedMeasuredPhases
from local_binary_relays_in_numbered_planar_sat_bundles import emit_connected_routes
from planar_independent_sets_in_named_buffered_sat_reference_words import triangle_rich_cubic


def ornament(graph, parent):
    p,x,y,z,t = range(len(graph),len(graph)+5)
    graph.add_edges_from(((parent,p),(p,x),(p,y),(x,z),(x,t),(y,z),(y,t),(z,t)))


def cubic_wall(k):
    base = nx.Graph()
    base.add_nodes_from(range(4*k*k))
    cells = {}
    for y in range(k):
        for x in range(k):
            n = 4*(y*k+x)
            cells[x,y] = tuple(range(n,n+4))
            nx.add_cycle(base,cells[x,y])
            if x:
                base.add_edge(cells[x-1,y][0],n+2)
            if y:
                base.add_edge(cells[x,y-1][1],n+3)
    for v in list(base):
        if base.degree[v]==2:
            ornament(base,v)
    assert set(dict(base.degree).values())=={3} and nx.is_planar(base)
    # The disjoint squares contract to every edge of the k-by-k grid.
    for (x,y),cell in cells.items():
        for q in ((x+1,y),(x,y+1)):
            if q in cells:
                assert any(base.has_edge(i,j) for i in cell for j in cells[q])
    return base


def edge_regions(base):
    host = nx.Graph()
    host.add_nodes_from(base)
    spines = {}
    for u,v in base.edges():
        middle = tuple(range(len(host),len(host)+4))
        spines[u,v] = (u,*middle,v)
        nx.add_path(host,spines[u,v])
        for a in middle:
            ornament(host,a)
    rich,_ = triangle_rich_cubic(host)
    assert len(rich)==703*len(base)
    return spines,rich


def native_spine(graph, chain):
    walk = [chain[0]]
    ports = []
    for u,v in zip(chain,chain[1:]):
        (a,b), = [(i,j) for i in graph[u] for j in graph[v] if graph.has_edge(i,j)]
        for mid,out,inward in ((a,u,b),(b,v,a)):
            p, = set(graph[mid])-{out,inward}
            tips = tuple(sorted(set(graph[p])-{mid}))
            assert len(tips)==2
            ports.append((mid,p,tips))
        walk.extend((a,b,v))
    return walk,ports


def routed_geometry(base):
    spines,graph = edge_regions(base)
    footprints = defaultdict(set)
    gates = {}
    phase_graph = nx.Graph()
    for (u,v),chain in spines.items():
        walk,ports = native_spine(graph,chain)
        for (i,j),(mid,p,tips) in zip(product(range(3),repeat=2),ports[:9],strict=True):
            position = walk.index(mid)
            for phase,route in (((u,i),walk[:position+1]),((v,j),walk[position:])):
                footprints[phase].update(route)
                footprints[phase].update((p,*tips))
            phase_graph.add_edge((u,i),(v,j))
            for bit,t in enumerate(tips):
                assert t not in gates
                gates[t] = ((u,i),(v,j),bit)
    return graph,footprints,gates,phase_graph


def printed_wall(base,decorated,*,exceptional=((0,0),),demands=None,target=None,repeats=None,seed=978211):
    """Emit a growing wall when requested. The solver receives just its print, pins and observations."""
    graph,footprints,gates,_ = routed_geometry(base)
    edges = []
    for u,v,bit in gates.values():
        if bit==0:
            desire = int((u[1],v[1]) in exceptional) if demands is None else demands[frozenset((u,v))]
            edges.append((u,v,desire))
    if target is None:
        target = base.number_of_edges() + base.number_of_edges()//2
    return emit_connected_routes(graph,footprints,gates,edges,target,decorated,repeats=repeats,seed=seed)


def conflicting_box_prices(base):
    """Edge-disjoint conflicting pairs have additive excess one each, attained by one word."""
    pairs = []
    used = set()
    for v in base:
        available = [tuple(sorted((v,u))) for u in base[v] if tuple(sorted((v,u))) not in used]
        if len(available)>=2:
            first,second = available[:2]
            used.update((first,second))
            pairs.append((v,first,second))
        if len(pairs)==base.number_of_edges()//8:
            break
    assert len(pairs)==base.number_of_edges()//8
    twist = {first:v for v,first,_ in pairs}
    patterns = list(product((0,1), repeat=3))
    rng = Random(170230+len(base))
    gauge = {v:rng.choice(patterns) for v in base}
    homogeneous = Counter()
    clean = tuple(int(i==j==0) for i,j in product(range(3),repeat=2))
    minima = {}
    demands = {}
    reference = 0
    for edge in sorted(tuple(sorted(e)) for e in base.edges()):
        u,v = edge
        at = twist.get(edge)
        table = tuple(d ^ int((at==u and i==0) or (at==v and j==0))
                      for d,(i,j) in zip(clean,product(range(3),repeat=2)))
        def cost(x,y):
            return sum((x[i]^y[j])!=d for d,(i,j) in zip(table,product(range(3),repeat=2)))
        best = [(x,y) for x,y in product(patterns,repeat=2) if cost(x,y)==1]
        assert len(best)==2 and not any(cost(x,y)==0 for x,y in product(patterns,repeat=2))
        minima[edge] = {u:{x for x,_ in best},v:{y for _,y in best}}
        reference += cost((0,0,0),(0,0,0))
        for (i,j),d in zip(product(range(3),repeat=2),table):
            demands[frozenset(((u,i),(v,j)))] = d ^ gauge[u][i] ^ gauge[v][j]
        for z in patterns:
            x = tuple(a^b for a,b in zip(z,gauge[u]))
            y = tuple(a^b for a,b in zip(z,gauge[v]))
            homogeneous[z] += cost(x,y)
    assert all(not minima[first][v] & minima[second][v] for v,first,second in pairs)
    assert reference==base.number_of_edges()+len(pairs)
    return len(pairs),reference,min(homogeneous.values()),demands


def numbered_transport(decorated):
    base = nx.complete_graph(4)
    graph,_ = triangle_rich_cubic(base)
    footprints, gates, edges = {}, [], []
    for u,v in base.edges():
        _,ports = native_spine(graph,(u,v))
        for _,parent,tips in ports:
            i = len(edges)
            region = {parent,*tips}
            footprints[2*i] = footprints[2*i+1] = region
            gates.extend(tips)
            edges.append((2*i,2*i+1,i%2))
    printed,case = emit_connected_routes(graph,footprints,gates,edges,0,decorated,repeats=1)
    reader = ConnectedMeasuredPhases(printed,case.layout.pins,case.observations,max_arity=4)
    named,report = reader.exact()
    assert len(reader.moves)==24 and max(map(len,reader.phases_at.values()))==2
    other = [bit for _,_,d in edges for bit in (1,1^d)]
    price,second = case.layout.native.complete(case.section(other))
    assert price==report['cost']==case.image.base and case.image.read(second)==tuple(other)
    for word in (named,second):
        assert respects(word,case.observations) and all(word[v]==b for v,b in case.layout.pins.items())
    strength = 2*len(graph)+31
    _,_,clauses,losses = checked_repeated_words(case.layout.native,case.layout.ref.pinned,strength,[named,second])
    assert losses==(strength*price,)*2
    print("numbered routing, phases, simultaneous occupancy, bag, losses, original evaluations",
          decorated,len(reader.moves),2,report['lifted_bag'],losses,2*clauses,flush=True)


def wall(side):
    base = cubic_wall(side)
    graph,footprints,gates,phase_graph = routed_geometry(base)
    occupancy = Counter(v for region in footprints.values() for v in region)
    depth = nx.single_source_shortest_path_length(graph,0)
    spans = {}
    for phase,region in footprints.items():
        assert nx.is_connected(graph.subgraph(region))
        assert max(nx.single_source_shortest_path_length(graph.subgraph(region),phase[0]).values())<=17
        spans[phase] = min(depth[v] for v in region),max(depth[v] for v in region)
    assert max(occupancy.values())<=6 and all(occupancy[v]==2 for v in gates)
    assert not nx.is_planar(phase_graph) and phase_graph.number_of_edges()==9*base.number_of_edges()
    assert all(phase_graph.has_edge((u,0),(v,0)) for u,v in base.edges())
    n,e = len(graph),base.number_of_edges()
    active = len(gates)
    target = e+e//2
    assert active==18*e
    order = list(gates)+sorted(set(graph)-set(gates))
    _,_,offset = tune_additive_cutoff(graph,order,active,0,target)
    r = 2*n+31
    pivots = (7*r+6)*n//2
    limit = Fraction(45*pivots,16)
    opt_yes,opt_no = r*(offset+2*e),r*(offset+4*e)
    assert opt_yes<limit<=opt_no
    conflicts,twisted,common,demands = conflicting_box_prices(base)
    assert twisted<=target<common and len(demands)==9*e
    # Compute the exact omitted price on these geometry-level signed gates.
    # All nonconstant mixed tables have range 2R and all ordinary tables have range zero.
    intervals = Counter((min(spans[a][0],spans[b][0]),max(spans[a][1],spans[b][1]))
                        for a,b,_ in gates.values())
    longest = max(b-a+1 for a,b in intervals)
    assert longest<=69
    budgets = []
    for period in (13,37,83,5000):
        best = min(sum(2*r*count for (a,b),count in intervals.items() if a+(h-a)%period<=b)
                   for h in range(min(period,max(depth.values())+2)))
        average = sum(Fraction(2*r*count*min(period,b-a+1),period) for (a,b),count in intervals.items())
        assert best<=average
        if period==5000:
            assert r*(offset+2*twisted)+average<limit
        budgets.append((period,best//r))
    print("wall side, old/physical/phase sites, gates, max congestion/span, treewidth lower, "
          "registered optima and threshold, omitted costs in R",side,len(base),n,len(footprints),active,
          max(occupancy.values()),longest,side-1,opt_yes,limit,opt_no,budgets,
          "incompatible pairs, attained logical cost, best common three-bit word",conflicts,twisted,common,flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--numbered",action="store_true",help="also receive both 24-phase microscopic controls")
    args = parser.parse_args()
    for side in (2,3,5):
        wall(side)
    if args.numbered:
        for layout in (False,True):
            numbered_transport(layout)
