"""Two old fields on cubic ladders or across a two-edge cut, with normalized interior counts."""

from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

import networkx as nx
import numpy as np

from check_independent_field_errors_on_original_planar_sat_vertices import registered_literal_replay
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import (
    ENDS, edge_minima, local_prices,
)
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from planar_independent_sets_in_named_buffered_sat_reference_words import triangle_rich_cubic


def cubic_ladder(columns, cap_side=None):
    """Each optional cap is a simple even prism with one deleted edge."""
    graph = nx.MultiGraph() if cap_side is None else nx.Graph()
    graph.add_nodes_from(range(2*columns))
    graph.add_edges_from((2*i,2*i+1) for i in range(columns))
    graph.add_edges_from((2*i+t,2*i+t+2) for i in range(columns-1) for t in (0,1))
    for end in (0,2*columns-2):
        if cap_side is None:
            graph.add_edge(end,end+1)
        else:
            cap = nx.circular_ladder_graph(cap_side)
            offset = len(graph)
            cap.remove_edge(0,1)
            graph.add_edges_from((offset+a,offset+b) for a,b in cap.edges())
            graph.add_edges_from(((end,offset),(end+1,offset+1)))
    assert set(dict(graph.degree).values()) == {3}
    assert nx.is_connected(graph) and nx.is_bipartite(graph) and nx.check_planarity(graph)[0]
    return graph, (0,2*(columns-1)+columns%2)


def transferred_ground(graph, fields):
    """Enumerate all old words in batches; use the literal twelve-interior minima and ways."""
    n = len(graph)
    assert n <= 22
    left, right = (sum(1 << u for u in side) for side in nx.bipartite.sets(graph))
    lows = np.array([int(x).bit_count() for x in range(1 << min(n,16))],dtype=np.int8)
    def pop(bits):
        return lows[bits & 65535]+lows[bits >> 16]
    table = edge_minima(0)
    mult = np.array([m//3 for _,m in table], dtype=np.int64)
    energies = np.array([e for e,_ in table],dtype=np.int32)
    assert tuple(mult) == (2,1,1,3)
    field_mask = sum(1 << u for u in fields)
    best = 0
    ground = []
    for start in range(0,1 << n,8192):
        bits = np.arange(start,min(start+8192,1 << n),dtype=np.int64)
        levels = -pop(bits).astype(np.int32)-4*pop(bits&field_mask)
        for u,v in graph.edges():
            addr = 2*((bits >> u)&1)+((bits >> v)&1)
            levels += energies[addr]
        low = int(levels.min())
        if low > best:
            continue
        if low < best:
            best, ground = low, []
        for x in bits[levels==low]:
            word = int(x)
            # Product only on minimizing candidates, using arbitrary-precision integers.
            ways = 1
            for u,v in graph.edges():
                ways *= int(mult[2*((word >> u)&1)+((word >> v)&1)])
            misses = (left&~word).bit_count(),(right&~word).bit_count()
            ground.append((word,min(misses),ways))
    return best,ground


def predicted_ladder(columns,cap_sites=0):
    hist = Counter()
    for i in range(1,columns):
        hist[min(i,columns-i)+cap_sites//2] += 6
    for j in range(1,columns-1):
        hist[min(j+1,columns-j)+cap_sites//2] += 8
    return hist


def interior_pair_checks():
    m = 6
    graph, _ = cubic_ladder(m)
    for i in range(m):
        for j in range(i+1,m):
            for row in (0,1):
                high = (2*i+row,2*j+(row^(i&1)^(j&1)^1))
                _, group = transferred_ground(graph,high)
                hist = Counter()
                for _,d,w in group:
                    hist[d] += w
                predicted = Counter()
                for cut in range(i+1,j+1):
                    predicted[min(cut,m-cut)] += 6
                for vacant in range(i+1,j):
                    predicted[min(vacant+1,m-vacant)] += 8
                assert hist == predicted and sum(hist.values()) == 14*(j-i)-8
    print("all 30 distinct opposite-shore choices in different columns",flush=True)


def ladder_checks():
    for m in range(2,9):
        graph, high = cubic_ladder(m)
        e0, clean = transferred_ground(graph,())
        e1, single = transferred_ground(graph,high[:1])
        e2, pair = transferred_ground(graph,high)
        hist = Counter()
        for _,d,w in pair:
            hist[d] += w
        assert all(d==0 for _,d,_ in clean+single)
        assert (len(clean),len(single),len(pair)) == (2,1,2*m-3)
        assert (e1-e0,e2-e0) == (-4,-7)
        assert hist == predicted_ladder(m) and sum(hist.values()) == 14*m-22
        print("all original ladder words", m, 1<<len(graph), sorted(hist.items()), flush=True)
    graph, high = cubic_ladder(2,cap_side=4)
    _, ground = transferred_ground(graph,high)
    assert len(graph) == 20 and len(ground) == 1 and ground[0][1:] == (5,6)
    print("simple 20-vertex capped ladder", 1<<20, ground, flush=True)
    graph, high = cubic_ladder(3,cap_side=4)
    _, ground = transferred_ground(graph,high)
    assert sorted((d,w) for _,d,w in ground) == [(5,6),(5,6),(6,8)]
    print("simple 22-vertex capped ladder", 1<<22, [(d,w) for _,d,w in ground], flush=True)


def adjacent_pair_checks():
    count = 0
    cube = nx.circular_ladder_graph(4)
    cube2 = nx.disjoint_union(cube,cube)
    cube2.remove_edges_from(((0,1),(8,9)))
    cube2.add_edges_from(((0,8),(1,9)))
    for graph in (cube,cube2):
        for edge in graph.edges():
            reduced = graph.copy()
            reduced.remove_edge(*edge)
            partners = list(nx.bridges(reduced))
            price, group = transferred_ground(graph,edge)
            clean = -5*graph.number_of_edges()-len(graph)//2
            assert price-clean+8 == (1 if partners else 2)
            if partners:
                assert len(group) == len(partners) and all(w==6 for _,_,w in group)
                if graph is cube2:
                    assert group[0][1] == 4
            count += 1
    print("adjacent original fields, each checked against all old words",count,flush=True)


def draw_integer(weights,rng):
    ticket = rng.randrange(sum(weights))
    for i,count in enumerate(weights):
        if ticket < count:
            return i
        ticket -= count
    raise ArithmeticError("empty integer conditional")


def conditional_ladder_word(graph,fields,q,rng):
    """Exact positive-temperature draw on the small original host and every edge interior."""
    rich,_ = triangle_rich_cubic(graph)
    n = len(graph)
    assert n <= 10
    # Match the construction's old-edge enumeration after its canonical relabel.
    edges = tuple(nx.convert_node_labels_to_integers(graph,ordering="sorted").edges())
    values = [local_prices(0,s,t) for s,t in ENDS]
    lo,hi = min(map(min,values)),max(map(max,values))
    a,b = q.numerator,q.denominator
    powers = {e:a**(e-lo)*b**(hi-e) for e in range(lo,hi+1)}
    buckets = []
    edge_mass = []
    for vals in values:
        groups = {}
        for word,e in enumerate(vals):
            groups.setdefault(e,[]).append(word)
        levels = tuple(sorted(groups))
        weights = [len(groups[e])*powers[e] for e in levels]
        buckets.append((groups,levels,weights))
        edge_mass.append(sum(weights))
    scale = gcd(*edge_mass)
    edge_mass = [w//scale for w in edge_mass]
    old_mass = []
    for word in range(1 << n):
        weight = 1
        for u in range(n):
            weight *= (b if word&(1<<u) else a)**(1+4*int(u in fields))
        for u,v in edges:
            weight *= edge_mass[2*((word>>u)&1)+((word>>v)&1)]
        old_mass.append(weight)
    old = draw_integer(old_mass,rng)
    logical = old
    for j,(u,v) in enumerate(edges):
        groups,levels,weights = buckets[2*((old>>u)&1)+((old>>v)&1)]
        chosen = rng.choice(groups[levels[draw_integer(weights,rng)]])
        logical |= chosen << (n+12*j)
    assert logical.bit_length() <= len(rich)
    _,ground = transferred_ground(graph,fields)
    den = sum(old_mass)
    floor_weight = sum(w for _,_,w in ground)
    tv = sum(abs(Fraction(old_mass[x],den)-Fraction(g,floor_weight))
             for x,g in {x:g for x,_,g in ground}.items())
    tv = (tv+1-Fraction(sum(old_mass[x] for x,_,_ in ground),den))/2
    assert tv <= (1 << len(rich))*q
    return logical,tv


def native_control():
    mobile, pins = cubic_ladder(3)
    size = len(triangle_rich_cubic(mobile)[0])
    mobile_q = grid_weight(COLD_CELL)**(2*size+31)
    logical, _ = conditional_ladder_word(mobile,pins,mobile_q,Random(219432))
    _,options = transferred_ground(mobile,pins)
    assert logical&63 in {word for word,_,_ in options}
    print("registered six-old-vertex mobile ground masses 6,6,8; sampled",logical&63,flush=True)
    graph, high = cubic_ladder(2)
    rich,_ = triangle_rich_cubic(graph)
    q = grid_weight(COLD_CELL)**(2*len(rich)+31)
    logical,tv = conditional_ladder_word(graph,high,q,Random(97128))
    assert logical & 15 == 5
    print("registered conditional old word", logical&15, "ground-TV bounded by 2^-",
          ((1 << len(rich))*q).denominator.bit_length()-((1 << len(rich))*q).numerator.bit_length()-1,
          flush=True)
    registered_literal_replay(rich,sum(1 << i for i in high),logical,original_vertices=len(graph))


if __name__ == "__main__":
    ladder_checks()
    interior_pair_checks()
    adjacent_pair_checks()
    native_control()
