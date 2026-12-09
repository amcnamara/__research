"""Balance both signed native SAT words along a separator order of the observed active pairs."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from math import isqrt

import networkx as nx

from minimizing_planar_fano_bands import layered_bags
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from planar_frustration_on_recovered_sat_pairs import PairSurface, active_rows, factor_frame
from recovering_sat_rows_from_pivot_pair_rectangles import observations, rectangle_predictions


def least_load_residue(depth, costs, period):
    """Sweep interval endpoints modulo the period, without expanding integer edge multiplicities."""
    change = Counter({0: 0})
    for v, d in depth.items():
        cost = costs[v]
        if cost >= period:
            continue  # Every residue pays this same cost.
        lo, hi = (d - cost + 1) % period, d % period
        change[lo] += cost
        if hi + 1 < period:
            change[hi + 1] -= cost
        if lo > hi:
            change[0] += cost
    best = None
    running = 0
    for level in sorted(change):
        running += change[level]
        if best is None or running < best[0]:
            best = running, level
    return best[1]


def balanced_separator(graph, loads=None):
    """Halve squared integer load with separator cost at most sqrt(12 times the input mass)."""
    n = len(graph)
    costs = dict.fromkeys(graph, 1) if loads is None else {v: loads[v] for v in graph}
    mass = sum(c*c for c in costs.values())
    if n <= 2:
        return {max(graph, key=lambda v: (costs[v], -v))}
    depth, bags, _ = layered_bags(graph, min(graph), vertex_cost=costs if loads is not None else None)
    if loads is None:
        period = min(range(1, isqrt(mass) + 2), key=lambda k: mass//k + 3*(k-1))
    else:
        period = isqrt((mass-1)//3) + 1
    level = least_load_residue(depth, costs, period)
    removed = {v for v, d in depth.items() if (d-level) % period < costs[v]}
    def heavy_part(part):
        return 2*sum(costs[v]**2 for v in part)>mass
    parts = list(nx.connected_components(graph.subgraph(set(graph)-removed)))
    heavy = next((part for part in parts if heavy_part(part)),None)
    if heavy is not None:
        middle = graph.subgraph(heavy)
        candidates = {tuple(sorted(heavy & bag)) for bag in bags}
        for cut in sorted(candidates,key=lambda s:(sum(costs[v] for v in s),s)):
            rest = middle.subgraph(heavy-set(cut))
            if not any(heavy_part(part) for part in nx.connected_components(rest)):
                removed.update(cut)
                break
        else:
            raise ArithmeticError("no face bag balanced its restricted planar band")
    if not removed or sum(costs[v] for v in removed)**2>12*mass:
        raise ArithmeticError("planar separator exceeded its proved size")
    return removed


def planar_order(graph, *, weighted=False):
    """List a separator before its children; no crossing between two completed children."""
    order = []
    loads = dict(graph.degree(weight="weight")) if weighted else None
    stack = sorted(nx.connected_components(graph),key=min,reverse=True)
    while stack:
        sites = stack.pop()
        host = graph.subgraph(sites)
        if len(sites)==1:
            order.extend(sites)
            continue
        cut = balanced_separator(host,loads)
        order.extend(sorted(cut))
        children = sorted(nx.connected_components(host.subgraph(sites-cut)),key=min,reverse=True)
        def size(part):
            return sum(loads[v]**2 for v in part) if weighted else len(part)
        mass = size(sites)
        if any(2*size(child)>mass for child in children):
            raise ArithmeticError("a planar separator left a component above half")
        stack.extend(children)
    return order


@dataclass
class Sweep:
    exterior: dict
    minimum_sum: int
    fixed_costs: tuple
    cutwidth: int
    field_bound: int
    conflict: int
    prefix: int
    native_prefix: int | None = None
    omitted_weight: int = 0


def active_instance(rows, pivots, *, omitted=(), greedy_planar=False, planarizer=None):
    active = active_rows(rows, pivots)
    counts = {}
    fields = Counter()
    for a,b in active:
        e = tuple(sorted((abs(a),abs(b))))
        counts.setdefault(e,[0,0])[1 ^ int(a<0) ^ int(b<0)] += 1
        for lit in (a,b):
            fields[abs(lit)] += 1-2*int(lit<0)
    graph = nx.Graph()
    graph.add_nodes_from(fields)
    graph.add_weighted_edges_from((u,v,abs(zeros-ones)) for (u,v),(zeros,ones) in counts.items()
                                  if zeros!=ones)
    if planarizer is not None:
        omitted = tuple(omitted) + tuple(planarizer(graph))
    for u,v in omitted:
        if not graph.has_edge(u,v):
            raise ValueError("a proposed omission is not a positive-weight active pair")
        graph.remove_edge(u,v)
    if greedy_planar and not nx.check_planarity(graph)[0]:
        kept = nx.Graph()
        kept.add_nodes_from(fields)
        by_weight = sorted(graph.edges(data=True),key=lambda edge:(-edge[2]['weight'], min(edge[:2]), max(edge[:2])))
        for u,v,data in by_weight:
            kept.add_edge(u,v,**data)
            if not nx.check_planarity(kept)[0]:
                kept.remove_edge(u,v)
        graph = kept
    surface = PairSurface(e for e in counts if graph.has_edge(*e))
    bits, price = surface.minimum(counts)
    for v in fields:
        bits.setdefault(v,0)
    conflict = sum(min(values) for values in counts.values())
    # Even on a removed support the constant minority price still belongs to the original rows.
    price += sum(min(values) for e,values in counts.items() if not graph.has_edge(*e))
    return graph, counts, fields, bits, price, conflict


def sweep(graph, counts, fields, seed, minimum, conflict, order):
    """Price all prefixes in linear time, including any number of zero-net signed pairs."""
    if len(order)!=len(graph) or set(order)!=set(graph):
        raise ValueError("the sweep must contain exactly the active named sites")
    bits = seed.copy()
    all_neighbors = defaultdict(list)
    omitted_weight = 0
    total = 0
    for (u,v),values in counts.items():
        weight = abs(values[0]-values[1])
        kept = graph.has_edge(u,v)
        if weight:
            all_neighbors[u].append((v,weight,kept))
            all_neighbors[v].append((u,weight,kept))
            if not kept:
                omitted_weight += weight
        total += values[1^bits[u]^bits[v]]
    initial_total = total
    twice_difference = sum(field*(1-2*bits[v]) for v,field in fields.items())
    boundary = width = 0
    visited = set()
    chosen = 0
    # Four times the two individual costs avoid all half-integral intermediate quantities.
    best = (2*total+abs(twice_difference),total)
    initial_difference = twice_difference
    best_total, best_difference = total, twice_difference
    for i,v in enumerate(order,1):
        for u,weight,kept in all_neighbors[v]:
            e = tuple(sorted((u,v)))
            parity = bits[u]^bits[v]
            total += counts[e][parity]-counts[e][1^parity]
            if kept:
                boundary += weight*(-1 if u in visited else 1)
        twice_difference -= 2*fields[v]*(1-2*bits[v])
        bits[v] ^= 1
        visited.add(v)
        width = max(width,boundary)
        key = 2*total+abs(twice_difference),total
        if key<best:
            best = key
            best_total, best_difference = total, twice_difference
            chosen = i
    if (boundary,total,twice_difference)!=(0,initial_total,-initial_difference):
        raise ArithmeticError("the complement sweep did not close")
    bits = seed.copy()
    for v in order[:chosen]:
        bits[v] ^= 1
    values = (2*best_total+best_difference,2*best_total-best_difference)
    if any(value%4 for value in values):
        raise ArithmeticError("nonintegral signed literal cost")
    costs = tuple(value//4 for value in values)
    field_bound = max(map(abs,fields.values()),default=0)
    if 4*max(costs)>2*(minimum+omitted_weight+width)+field_bound:
        raise ArithmeticError("the measured width and site field certificate failed")
    return Sweep(bits,minimum,costs,width,field_bound,conflict,chosen,omitted_weight=omitted_weight)


def pivot_options(rows, side):
    by_pivot,by_pair,h = observations(rows)
    frames = [("constant",dict.fromkeys(by_pivot,0))]
    try:
        try:
            z,_ = factor_frame(by_pivot,by_pair,h)
        except ValueError:
            labels,_,_ = rectangle_predictions(by_pivot,by_pair,h,side)
            z,_ = factor_frame(by_pivot,by_pair,labels)
        if len(set(z.values()))>1:
            frames.append(("observed",z))
    except ValueError:
        pass
    for name,z in frames:
        for gauge in (0,1):
            yield name,gauge,{p:value^gauge for p,value in z.items()}


def best_native_prefix(rows, seed, order):
    """Minimize the worse true pivot-optimized cost over the entire displayed sequence."""
    bits = seed.copy()
    incidence = defaultdict(list)
    bank_counts = defaultdict(lambda:[[0,0],[0,0]])
    for p,a,b in rows:
        pv, bank = abs(p), int(p<0)
        counts = bank_counts[pv]
        for u,v in ((a,b),(b,a)):
            incidence[abs(u)].append((pv,bank,int(u<0),v))
        ta, tb = bits[abs(a)] ^ int(a<0), bits[abs(b)] ^ int(b<0)
        if ta==tb:
            counts[ta][bank] += 1
    total = [sum(min(counts[c]) for counts in bank_counts.values()) for c in (0,1)]
    best = tuple(total)
    chosen = 0
    for j,u in enumerate(order,1):
        changed = {pv for pv,_,_,_ in incidence[u]}
        for c in (0,1):
            total[c] -= sum(min(bank_counts[pv][c]) for pv in changed)
        for pv,bank,neg,other in incidence[u]:
            old = bits[u] ^ neg
            partner = bits[abs(other)] ^ int(other<0)
            if old==partner:
                bank_counts[pv][old][bank] -= 1
            else:
                bank_counts[pv][partner][bank] += 1
        bits[u] ^= 1
        for c in (0,1):
            total[c] += sum(min(bank_counts[pv][c]) for pv in changed)
        if (max(total),sum(total))<(max(best),sum(best)):
            best,chosen = tuple(total),j
    bits = seed.copy()
    for v in order[:chosen]:
        bits[v] ^= 1
    return bits,best,chosen


def ordered_numbered_file(path, side=6, *, greedy_planar=True, planarizer=None):
    """Compare the two physical words obtained at each finite certified prefix."""
    wire = PackedNative(path)
    rows = wire.raw.rows
    names = {abs(v) for _,a,b in rows for v in (a,b)}
    best = None
    for label,gauge,pivots in pivot_options(rows,side):
        try:
            graph,counts,fields,seed,price,conflict = active_instance(
                rows,pivots,greedy_planar=greedy_planar,planarizer=planarizer)
        except ValueError as exc:
            if 'nonplanar' in str(exc):
                continue
            raise
        for ordering,order in (("names",sorted(graph)),("planar",planar_order(graph)),
                               ("weighted planar",planar_order(graph,weighted=True))):
            trial = sweep(graph,counts,fields,seed,price,conflict,order)
            full = dict.fromkeys(names,0)
            full.update(seed)
            all_order = sorted(names) if ordering=="names" else order+sorted(names-set(graph))
            actual, measured, trial.native_prefix = best_native_prefix(rows,full,all_order)
            # Spectator vertices can separate equal active prefixes in the sorted-name order.
            # Price its certified fixed prefix too, with the original spectator section.
            fixed_full = dict.fromkeys(names,0)
            fixed_full.update(trial.exterior)
            fixed_result = tuple(wire.word(fixed_full,flip) for flip in (0,1))
            result = tuple(wire.word(actual,flip) for flip in (0,1))
            scores = tuple(cost for _,cost in result)
            if scores!=measured:
                raise ArithmeticError("the two incremental native prices disagree with their full words")
            fixed_scores = tuple(cost for _, cost in fixed_result)
            if any(score>fixed for score,fixed in zip(fixed_scores,trial.fixed_costs)):
                raise ArithmeticError("physical pivots exceeded the certified prefix costs")
            if (max(fixed_scores),sum(fixed_scores))<(max(scores),sum(scores)):
                result,scores = fixed_result,fixed_scores
                trial.native_prefix = None
            key = max(scores),sum(scores)
            if best is None or key<best[0]:
                best = key,(label,gauge,ordering),trial,result
    if best is None:
        raise ValueError("no tested pivot word has a planar positive-weight active support")
    return best[1:]
