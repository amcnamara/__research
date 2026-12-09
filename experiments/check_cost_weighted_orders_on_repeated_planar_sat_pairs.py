"""Compare load-weighted and cardinality separators on repeated signed native SAT pairs."""

from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import networkx as nx

from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_two_orientations_from_a_planar_sat_order import connected_lanes
from matching_individual_pairs_on_linear_signed_sat_stars import CoupledLoss
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from planar_frustration_on_recovered_sat_pairs import planar_numbered_file
from sweeping_planar_orders_for_two_native_sat_words import (
    active_instance, balanced_separator, best_native_prefix, least_load_residue, ordered_numbered_file,
    pivot_options, planar_order, sweep,
)


def width(graph, order):
    visited = set()
    current = maximum = 0
    for v in order:
        current += sum(data['weight'] * (-1 if u in visited else 1)
                       for u, data in graph[v].items())
        maximum = max(maximum, current)
        visited.add(v)
    assert current == 0 and visited == set(graph)
    return maximum


def interval_checks():
    rng = Random(9012)
    for i in range(2400):
        k = rng.randrange(1, 50)
        loads = {v: rng.randrange(1, 3*k+1) for v in range(1+i%15)}
        depths = {v: cost + rng.randrange(1+7*k) for v, cost in loads.items()}
        def charge(level):
            return sum(cost for v, cost in loads.items() if (depths[v]-level)%k < cost)
        assert least_load_residue(depths,loads,k) == min(range(k),key=charge)
    huge = 2**180
    assert least_load_residue({0:huge,1:2*huge-1},{0:huge,1:huge-1},huge) == 0
    print('Compared 2400 residue sweeps and a 181-bit period',flush=True)


def atlas_checks():
    rng = Random(228)
    count = 0
    for g in nx.graph_atlas_g():
        if not len(g) or not nx.is_connected(g) or not nx.check_planarity(g)[0]:
            continue
        costs = {v: rng.randrange(1,30) for v in g}
        costs[min(g)] *= 1 + 99*(count%2)
        mass = sum(c*c for c in costs.values())
        cut = balanced_separator(g,costs)
        assert sum(costs[v] for v in cut)**2 <= 12*mass
        assert all(2*sum(costs[v]**2 for v in part) <= mass
                   for part in nx.connected_components(g.subgraph(set(g)-cut)))
        for u,v in g.edges:
            g[u][v]['weight'] = rng.choice((1,3,7,2**35))
        g.add_nodes_from((-2,-1))
        weighted = planar_order(g,weighted=True)
        assert len(weighted)==len(g) and width(g,weighted)**2 <= 144*sum(
            x*x for _,x in g.degree(weight='weight'))
        count += 1
    print('Verified load, balance, order and isolated vertices on',count,'planar atlas graphs',flush=True)


def stressed_path(n):
    path = nx.path_graph(range(1,n+1))
    first = balanced_separator(path)
    for u,v in path.edges:
        path[u][v]['weight'] = n if u in first or v in first else 1
    return path


def path_checks():
    for n in (32,64,128,256,512):
        host = stressed_path(n)
        m = sum(data['weight']==n for _,_,data in host.edges(data=True))
        old = width(host,planar_order(host))
        new = width(host,planar_order(host,weighted=True))
        assert old >= n*m and n <= new < old and width(host,sorted(host))==n
        print('Path sites, heavy edges, cardinality/weighted/name widths',n,m,old,new,n,flush=True)


def repeated_path_groups(n):
    path = stressed_path(n)
    fresh = 2*n+1
    def new_pair():
        nonlocal fresh
        pair = fresh,fresh+1
        fresh += 2
        return pair
    common = new_pair()
    first_link = common
    groups = []
    for weight,color in product((n,1),range(2)):
        matching = [(u,v) for u,v,data in path.edges(data=True)
                    if data['weight']==weight and u%2==color]
        for start in range(0,len(matching),14):
            left = matching[start:start+14]
            right = [(u+n,v+n) for u,v in left]
            while len(left)<14:
                left.append(new_pair())
                right.append(new_pair())
            following = new_pair()
            groups.append((left+[common],right+[following],weight))
            common = following
    first_pivot = fresh
    rows = []
    for left,right,copies in groups:
        for j in range(copies):
            rows.extend((fresh,u,-v) for u,v in left)
            rows.extend((-fresh,u,v) for u,v in right)
            fresh += 1
    assert len(rows)==30*(fresh-first_pivot)
    return rows,first_link


def joined_rows(n,repeats):
    path,connector = repeated_path_groups(n)
    count = len(path)//30
    tile_size = 4*repeats+30
    tiles = (4*count+tile_size-1)//tile_size
    squares = connected_lanes(tiles,repeats)
    lane_link = tuple(abs(v) for v in squares[29][1:])
    # Glue a single equal-target incidence. The two paths and the square chain
    # retain disjoint positive-weight exterior cores.
    def exterior(rows):
        return {abs(v) for _,a,b in rows for v in (a,b)}
    lane_names = exterior(squares)
    mapping = dict(zip(connector,lane_link,strict=True))
    fresh = max(lane_names)+1
    for v in sorted(exterior(path)-set(connector)):
        mapping[v] = fresh
        fresh += 1
    renamed = [(p,mapping[abs(a)]*(1 if a>0 else -1),mapping[abs(b)]*(1 if b>0 else -1))
               for p,a,b in path]
    joined = []
    for source in (squares,renamed):
        for start in range(0,len(source),30):
            block = source[start:start+30]
            assert len({abs(v) for _,a,b in block for v in (a,b)})==60
            joined.extend(((fresh if p>0 else -fresh),a,b) for p,a,b in block)
            fresh += 1
    return joined,tiles,count


def raw_checks(folder):
    repeats = 600
    rows,tiles,path_pivots = joined_rows(16,repeats)
    pivots = len(rows)//30
    prior_price = (29*repeats//2)*tiles
    assert 16*prior_price>=45*pivots
    for decorated in (False,True):
        file = folder/'joined.rows'
        digest = write_native(file,rows,decorated)
        wire = PackedNative(file)
        raw = wire.raw.rows
        def scores(outputs):
            return tuple(word.score(wire.rows) for word,_ in outputs)
        _,_,parent = planar_numbered_file(file)
        parent_costs = scores(parent)
        assert sorted(parent_costs)==[0,prior_price]
        tag,_,outputs = ordered_numbered_file(file)
        result = scores(outputs)
        measured = []
        names = {abs(v) for _,a,b in raw for v in (a,b)}
        for label,gauge,z in pivot_options(raw,6):
            if label!='observed':
                continue
            graph,counts,fields,x,A,B = active_instance(raw,z)
            loads = dict(graph.degree(weight='weight'))
            assert sum(loads.values())==30*pivots-4*B and A==prior_price
            order = planar_order(graph,weighted=True)
            fitted = sweep(graph,counts,fields,x,A,B,order)
            assert 16*max(fitted.fixed_costs)<45*pivots
            fixed = dict.fromkeys(names,0)
            fixed.update(fitted.exterior)
            optimized = scores(tuple(wire.word(fixed,c) for c in (0,1)))
            initial = dict.fromkeys(names,0)
            initial.update(x)
            best,expected,_ = best_native_prefix(raw,initial,order+sorted(names-set(graph)))
            full = scores(tuple(wire.word(best,c) for c in (0,1)))
            assert full==expected and all(a<=b for a,b in zip(optimized,fitted.fixed_costs))
            measured.append((gauge,fitted.cutwidth,fitted.field_bound,fitted.fixed_costs,optimized,full))
        assert len(measured)==2 and 16*max(result)<45*pivots
        banks = [[[(a,b) for p,a,b in raw[j:j+30] if (p<0)==side] for side in (False,True)]
                 for j in range(0,len(raw),30)]
        products = []
        for reverse in (False,True):
            law = CoupledLoss(banks,names,{})
            if reverse:
                law.roots.reverse()
            bits = law.fill(False)[0]
            products.append(scores(tuple(wire.word(bits,c) for c in (0,1))))
        print('Repeated path and square native',len(wire.rows),digest,'pivots',pivots,
              'path pivots',path_pivots,'minimum',parent_costs,'selected',tag,result,
              'product orders',products,'weighted fixed prefixes',measured,flush=True)


if __name__=='__main__':
    interval_checks()
    atlas_checks()
    path_checks()
    with TemporaryDirectory() as folder:
        raw_checks(Path(folder))
