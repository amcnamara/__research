"""Balance both signed native SAT words along a separator order of the observed active pairs."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from math import isqrt

import networkx as nx

from minimizing_planar_fano_bands import layered_bags
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from planar_frustration_on_recovered_sat_pairs import PairSurface, active_rows, factor_frame
from recovering_sat_rows_from_pivot_pair_rectangles import observations, rectangle_predictions


def balanced_separator(graph):
    """Return a half-balanced set of at most 2 sqrt(3n) vertices on a connected planar graph."""
    n = len(graph)
    if n <= 2:
        return {min(graph)}
    depth, bags, _ = layered_bags(graph, min(graph))
    period = min(range(1,isqrt(n)+2), key=lambda k:n//k+3*(k-1))
    sizes = Counter(d % period for d in depth.values())
    level = min(range(period),key=lambda r:sizes[r])
    removed = {v for v,d in depth.items() if d%period==level}
    parts = list(nx.connected_components(graph.subgraph(set(graph)-removed)))
    heavy = next((part for part in parts if 2*len(part)>n),None)
    if heavy is not None:
        middle = graph.subgraph(heavy)
        candidates = {tuple(sorted(heavy & bag)) for bag in bags}
        for cut in sorted(candidates,key=lambda s:(len(s),s)):
            rest = middle.subgraph(heavy-set(cut))
            if all(2*len(part)<=n for part in nx.connected_components(rest)):
                removed.update(cut)
                break
        else:
            raise ArithmeticError("no face bag balanced its restricted planar band")
    if not removed or len(removed)**2>12*n:
        raise ArithmeticError("planar separator exceeded its proved size")
    return removed


def planar_order(graph):
    """List a separator before its children; no crossing between two completed children."""
    order = []
    stack = sorted(nx.connected_components(graph),key=min,reverse=True)
    while stack:
        sites = stack.pop()
        host = graph.subgraph(sites)
        cut = balanced_separator(host)
        order.extend(sorted(cut))
        children = sorted(nx.connected_components(host.subgraph(sites-cut)),key=min,reverse=True)
        if any(2*len(child)>len(sites) for child in children):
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


def active_instance(rows, pivots):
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
    surface = PairSurface(e for e,(zeros,ones) in counts.items() if zeros!=ones)
    bits, price = surface.minimum(counts)
    for v in fields:
        bits.setdefault(v,0)
    conflict = sum(min(values) for values in counts.values())
    # surface.minimum already charged the minority count on every nontied edge.
    price += sum(zeros for zeros,ones in counts.values() if zeros==ones)
    return graph, counts, fields, bits, price, conflict


def sweep(graph, counts, fields, seed, minimum, conflict, order):
    """Price all prefixes in linear time, including any number of zero-net signed pairs."""
    if len(order)!=len(graph) or set(order)!=set(graph):
        raise ValueError("the sweep must contain exactly the active named sites")
    bits = seed.copy()
    total = minimum
    twice_difference = sum(field*(1-2*bits[v]) for v,field in fields.items())
    boundary = width = 0
    visited = set()
    chosen = 0
    # Four times the two individual costs avoid all half-integral intermediate quantities.
    best = (2*total+abs(twice_difference),total)
    initial_difference = twice_difference
    best_total, best_difference = total, twice_difference
    for i,v in enumerate(order,1):
        for u,data in graph[v].items():
            e = tuple(sorted((u,v)))
            parity = bits[u]^bits[v]
            total += counts[e][parity]-counts[e][1^parity]
            boundary += data['weight']*(-1 if u in visited else 1)
        twice_difference -= 2*fields[v]*(1-2*bits[v])
        bits[v] ^= 1
        visited.add(v)
        width = max(width,boundary)
        key = 2*total+abs(twice_difference),total
        if key<best:
            best = key
            best_total, best_difference = total, twice_difference
            chosen = i
    if (boundary,total,twice_difference)!=(0,minimum,-initial_difference):
        raise ArithmeticError("the complement sweep did not close")
    bits = seed.copy()
    for v in order[:chosen]:
        bits[v] ^= 1
    values = (2*best_total+best_difference,2*best_total-best_difference)
    if any(value%4 for value in values):
        raise ArithmeticError("nonintegral signed literal cost")
    costs = tuple(value//4 for value in values)
    field_bound = max(map(abs,fields.values()),default=0)
    if 4*max(costs)>2*(minimum+width)+field_bound:
        raise ArithmeticError("the measured width and site field certificate failed")
    return Sweep(bits,minimum,costs,width,field_bound,conflict,chosen)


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


def ordered_numbered_file(path, side=6):
    """Compare the two physical words obtained at each finite certified prefix."""
    wire = PackedNative(path)
    rows = wire.raw.rows
    names = {abs(v) for _,a,b in rows for v in (a,b)}
    best = None
    for label,gauge,pivots in pivot_options(rows,side):
        try:
            graph,counts,fields,seed,price,conflict = active_instance(rows,pivots)
        except ValueError as exc:
            if 'nonplanar' in str(exc):
                continue
            raise
        for ordering,order in (("names",sorted(graph)),("planar",planar_order(graph))):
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
