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
from few_field_draws_from_numbered_ornamented_sat_stars import acquire_ornaments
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
    if demands is not None:
        gates = {t:spec for t,spec in gates.items() if frozenset(spec[:2]) in demands}
        if {frozenset(spec[:2]) for spec in gates.values()}!=set(demands):
            raise ValueError("a supplied signed request lies outside the routed edge boxes")
    edges = []
    for u,v,bit in gates.values():
        if bit==0:
            desire = int((u[1],v[1]) in exceptional) if demands is None else demands[frozenset((u,v))]
            edges.append((u,v,desire))
    if target is None:
        target = base.number_of_edges() + base.number_of_edges()//2
    return emit_connected_routes(graph,footprints,gates,edges,target,decorated,repeats=repeats,seed=seed)


def open_twin_quotient(graph):
    classes = {}
    labels = {}
    for v in graph:
        neighbors = frozenset(graph[v])
        labels[v] = classes.setdefault(neighbors,len(classes))
    quotient = nx.Graph()
    quotient.add_nodes_from(classes.values())
    quotient.add_edges_from((labels[u],labels[v]) for u,v in graph.edges())
    return labels,quotient


def sparse_signed_boxes(base):
    """Both signs use identical gates. Partial boxes distinguish the three coordinates at every home."""
    edges = base.number_of_edges()
    count = edges//16
    taken,full,twists = set(),set(),{}
    for center in base:
        free = [v for v in base[center] if v not in taken]
        if center not in taken and len(free)>=2 and len(twists)<count:
            u,v = free[:2]
            first,second = frozenset((u,center)),frozenset((v,center))
            taken.update((u,center,v))
            full.update((first,second))
            twists[first] = center
    assert len(twists)==count and len(full)==2*count
    patterns = list(product((0,1),repeat=3))
    rng = Random(50137+len(base))
    gauge = {v:rng.choice(patterns) for v in base}
    favorable,opposite = {},{}
    prices = [0,0]
    common = Counter()
    minima = {}
    for u,v in base.edges():
        e = frozenset((u,v))
        support = [(i,j) for i,j in product(range(3),repeat=2) if e in full or j!=(i+1)%3]
        at = twists.get(e)
        yes = [int(i==j==0) ^ int((at==u and i==0) or (at==v and j==0)) for i,j in support]
        no = [int(i==j==0 or (e in full and i==j==1)) for i,j in support]
        def cost(word,left,right):
            return sum((left[i]^right[j])!=d for (i,j),d in zip(support,word,strict=True))
        best = [(x,y) for x,y in product(patterns,repeat=2) if cost(yes,x,y)==1]
        minima[e] = {u:{x for x,_ in best},v:{y for _,y in best}}
        assert min(cost(yes,x,y) for x,y in product(patterns,repeat=2))==1
        assert min(cost(no,x,y) for x,y in product(patterns,repeat=2))==1+int(e in full)
        prices[0] += cost(yes,patterns[0],patterns[0])
        prices[1] += cost(no,patterns[0],patterns[0])
        for (i,j),a,b in zip(support,yes,no,strict=True):
            key = frozenset(((u,i),(v,j)))
            favorable[key] = a^gauge[u][i]^gauge[v][j]
            opposite[key] = b^gauge[u][i]^gauge[v][j]
        for pattern in patterns:
            x = tuple(a^b for a,b in zip(pattern,gauge[u]))
            y = tuple(a^b for a,b in zip(pattern,gauge[v]))
            common[pattern] += cost(yes,x,y)
    for first,center in twists.items():
        second, = (e for e in full if center in e and e!=first)
        assert not minima[first][center]&minima[second][center]
    assert prices==[edges+count,edges+2*count]
    return favorable,opposite,prices,min(common.values())


def sparse_twin_test(side,base,graph,gates,phase_graph):
    _,dense_quotient = open_twin_quotient(phase_graph)
    assert nx.is_planar(dense_quotient)
    yes,no,prices,common = sparse_signed_boxes(base)
    logical = nx.Graph([tuple(edge) for edge in yes])
    labels,quotient = open_twin_quotient(logical)
    assert not nx.is_planar(quotient) and set(yes)==set(no)
    assert len({frozenset(quotient[v]) for v in quotient})==len(quotient)
    assert len({frozenset({v,*quotient[v]}) for v in quotient})==len(quotient)
    compass = range(4*side*side)
    assert len({labels[v,0] for v in compass})==len(compass)
    assert all(quotient.has_edge(labels[u,0],labels[v,0]) for u,v in base.subgraph(compass).edges())
    selected = [t for t,r in gates.items() if frozenset(r[:2]) in yes]
    assert len(selected)==2*len(yes)
    e = base.number_of_edges()
    target = e+e//16+e//32
    order = selected+sorted(set(graph)-set(selected))
    _,_,offset = tune_additive_cutoff(graph,order,len(selected),0,target)
    n = len(graph)
    r = 2*n+31
    limit = Fraction(45*(7*r+6)*n,32)
    scores = [r*(offset+2*price) for price in prices]
    error = Fraction(2*r*len(selected)*69,65536)
    assert scores[0]+error<limit<=scores[1]-error and target<common
    print("sparse wall, old optimum at each sign, best common word, dense/sparse quotient sizes, "
          "sparse nonplanar quotient, retained width lower, native scores and cutoff",
          side,prices,common,len(dense_quotient),len(quotient),side-1,scores,limit,flush=True)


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
    recovered,nodes,old_edges = acquire_ornaments(graph,require_bipartite=False)
    assert len(recovered)==37*len(base) and len(nodes)==len(graph)
    assert 2*len(old_edges)==3*len(recovered)
    occupancy = Counter(v for region in footprints.values() for v in region)
    depth = nx.single_source_shortest_path_length(graph,0)
    spans = {}
    for phase,region in footprints.items():
        assert nx.is_connected(graph.subgraph(region))
        assert max(nx.single_source_shortest_path_length(graph.subgraph(region),phase[0]).values())<=17
        spans[phase] = min(depth[v] for v in region),max(depth[v] for v in region)
    compass = set(range(4*side*side))
    nearest = nx.multi_source_dijkstra_path_length(graph,compass,weight=None)
    assert max(nearest.values())<=64
    for root in (0,4*side*side-1):
        along_homes = nx.single_source_shortest_path_length(base,root)
        physical = nx.single_source_shortest_path_length(graph,root)
        assert all(physical[v]==15*d for v,d in along_homes.items())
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
    sparse_twin_test(side,base,graph,gates,phase_graph)


def unavoidable_range(side,period):
    if side<200 or period<16:
        raise ValueError("the every-residue wall lower bound requires side >=200 and period >=16")
    rows = (side-1)//32+1
    near = 94+45*(rows-1)
    far = 15*(side//2)-64
    assert far-near>=5*side
    least_levels = min((far-h)//period-(near-1-h)//period for h in range(period))
    assert least_levels>=5*side//period
    return 36*rows*(5*side//period)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--numbered",action="store_true",help="also receive both 24-phase microscopic controls")
    args = parser.parse_args()
    for side in (2,3,5):
        wall(side)
    prices = [unavoidable_range(s,5000) for s in (200,1000,2000,6400)]
    assert prices[0]==0 and all(p>0 for p in prices[1:])
    print("every root and residue, analytic minimum removed price in units of R",prices,flush=True)
    if args.numbered:
        for layout in (False,True):
            numbered_transport(layout)
