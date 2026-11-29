"""Recognize and minimize a switched sum of signed exterior-component loss tables."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from recovering_signed_five_row_paths import recover_printed_junctions
from reconciling_local_words_at_balanced_pivots import distinct_component_slots
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def local_tables(model, bit_budget):
    tables = model.pivot_tables(bit_budget)
    return {c: f for c, f in zip(model.sites, tables) if max(f.costs.values(), default=0)}


def mixed_ranges(tables, context_budget):
    """Compute the signed range on common contexts, after summing all relevant terms."""
    contributors = defaultdict(list)
    for table in tables.values():
        for pair in combinations(sorted(table.sites), 2):
            contributors[pair].append(table)
    result = {}
    for (p, q), factors in contributors.items():
        context = sorted({v for f in factors for v in f.sites} - {p, q})
        if len(context) > context_budget:
            raise ValueError("mixed derivative exceeds the supplied common-context budget")
        low = high = None
        for bits in product((0, 1), repeat=len(context)):
            assign = dict(zip(context, bits))
            diff = 0
            for a, b in product((0, 1), repeat=2):
                assign[p], assign[q] = a, b
                value = sum(f.value(assign) for f in factors)
                diff += value if a == b else -value
            low = diff if low is None else min(low, diff)
            high = diff if high is None else max(high, diff)
        result[p, q] = (low, high)
    return result


def switching_bits(pivots, ranges):
    """Try the exact parity requirements, then return a measured approximate gauge."""
    graph = defaultdict(list)
    for (p, q), (low, high) in ranges.items():
        stay, flip = max(0, high), max(0, -low)
        if stay != flip:
            parity = int(flip < stay)
            graph[p].append((q, parity))
            graph[q].append((p, parity))
    gauge = {}
    for root in sorted(pivots):
        if root in gauge:
            continue
        gauge[root] = 0
        stack = [root]
        while stack:
            p = stack.pop()
            for q, parity in graph[p]:
                if q not in gauge:
                    gauge[q] = gauge[p]^parity
                    stack.append(q)
    return gauge


def positive_curvatures(ranges, gauge):
    correction = {}
    for (p, q), (low, high) in ranges.items():
        amount = -low if gauge[p]^gauge[q] else high
        if amount > 0:
            correction[p, q] = amount
    return correction


def chain_minimum(tables, gauge, correction, half):
    """Minimize twice the switched integer cost plus the indicated cut penalties."""
    neighbors = defaultdict(list)
    for f in tables.values():
        for p in f.sites:
            neighbors[p].append(f)
    edges = defaultdict(list)
    for (p, q), b in correction.items():
        edges[p].append((q,b))
        edges[q].append((p,b))
    sites = sorted(neighbors)
    if not sites:
        return dict(gauge), 0, 0
    zero = dict(gauge)
    start = 2*sum(f.value(zero) for f in tables.values())
    best_cost, best = start, zero.copy()
    lower = 2*sum(min(f.costs.values()) for f in tables.values())
    norm_squared = sum((2*min(half,sum(f.oscillation() for f in neighbors[p]))
                        +sum(b for _, b in edges[p]))**2 for p in sites)
    if norm_squared == 0:
        return best,best_cost,0
    scale = 2*norm_squared
    point = dict.fromkeys(sites,0)
    sum_gradient = dict.fromkeys(sites,0)
    for iteration in range(1, 4*len(sites)*norm_squared+1):
        if best_cost == lower:
            return best, best_cost, iteration-1
        value = start
        word = zero.copy()
        gradient = {}
        order = sorted(sites, key=lambda p: (-point[p], p))
        best_prefix, chain_price = 0, best_cost
        for i, p in enumerate(order, 1):
            before = sum(f.value(word) for f in neighbors[p])
            word[p] ^= 1
            delta = 2*(sum(f.value(word) for f in neighbors[p])-before)
            delta += sum(b if word[q] == gauge[q] else -b for q,b in edges[p])
            value += delta
            gradient[p] = delta
            if value < chain_price:
                best_prefix, chain_price = i, value
        if best_prefix:
            best_cost, best = chain_price, zero.copy()
            for p in order[:best_prefix]:
                best[p] ^= 1
        lower = max(lower, start+sum(min(0, d) for d in gradient.values()))
        for p in sites:
            sum_gradient[p] += gradient[p]
            point[p] = min(scale, max(0, point[p]-gradient[p]))
        negative_mass = sum(max(0,-v) for v in sum_gradient.values())
        lower = max(lower,start-negative_mass//iteration)
    return best, best_cost, iteration


@dataclass
class SwitchedWord:
    loss: int
    word: dict
    switch: dict
    curvatures: dict
    omitted_components: frozenset
    dropped_rows: int
    active_dropped: int
    twice_corrected_minimum: int
    iterations: int


def minimize_received(clauses, bit_budget, context_budget, *, omit=(), max_extra_omissions=0, half=15):
    model = ExteriorComponents(clauses, half)
    required = frozenset(omit)
    if not required <= model.sites.keys() or max_extra_omissions < 0:
        raise ValueError("supply observed component names and a nonnegative omission budget")
    all_tables = local_tables(model,bit_budget)
    optional = sorted(all_tables.keys()-required)
    best = None
    for size in range(min(max_extra_omissions,len(optional))+1):
        for extra in combinations(optional,size):
            removed = required.union(extra)
            kept = {c:f for c,f in all_tables.items() if c not in removed}
            ranges = mixed_ranges(kept,context_budget)
            switch = switching_bits(model.pivots,ranges)
            penalties = positive_curvatures(ranges,switch)
            price = sum(len(model.by_component[c]) for c in removed)+2*sum(penalties.values())
            if best is None or price < best[0]:
                best = (price,removed,kept,switch,penalties)
        if best[0] == 0:
            break
    _, omitted,tables,gauge,correction = best
    pivots, twice_min, steps = chain_minimum(tables,gauge,correction,half)
    true, word = model.complete_pivots(pivots,bit_budget)
    dropped = [row for c in omitted for row in model.by_component[c]]
    active = sum(pivots[abs(p)] == int(p < 0) for p,_,_ in dropped)
    return SwitchedWord(true, word, gauge, correction, omitted, len(dropped), active, twice_min, steps)


def native_switched_word(printed, bit_budget, context_budget):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    result = minimize_received(source,bit_budget,context_budget)
    full = _physical_word(printed,source,decorated,mapping,result.word,result.loss)
    return result, full


def minimal_unsatisfiable_edges(rows):
    sites = {abs(v) for _,a,b in rows for v in (a,b)}
    def feasible(indices):
        return named_two_sat(sites,[rows[i][1:] for i in indices]) is not None
    keep = list(range(len(rows)))
    if feasible(keep):
        return []
    for i in tuple(keep):
        subset = [j for j in keep if j != i]
        if not feasible(subset):
            keep = subset
    return keep


def subdivided_row(row, fresh, count, half):
    p,a,b = row
    inside = list(range(fresh,fresh+count))
    marked = tuple(range(fresh+count,fresh+2*count))
    fresh += 2*count
    built = [(p,a,inside[0])]
    for i, mark in enumerate(marked):
        right = inside[i+1] if i+1 < count else b
        built.append((mark,-inside[i],right))
        for j in range(1,2*half):
            built.append((mark if j < half else -mark,fresh,fresh+1))
            fresh += 2
    return built,marked,fresh


def subdivide_nonzero_components(clauses, *, half=15, price=1):
    """Preserve the compact gap while exposing noncancelling mixed derivatives."""
    model = ExteriorComponents(clauses,half)
    if not distinct_component_slots(model) or not isinstance(price,int) or price < 1:
        raise ValueError("this construction needs distinct pivot slots and a positive integer price")
    fresh = 1+max((abs(v) for row in model.rows for v in row),default=0)
    output, records = [], []
    for c, rows in model.by_component.items():
        witness = minimal_unsatisfiable_edges(rows)
        if not witness:
            output.extend(rows)
            continue
        selected = witness[0]
        count = 2*(isqrt(price*len(rows)-1)+2)
        output.extend(row for i,row in enumerate(rows) if i != selected)
        built,marked,fresh = subdivided_row(rows[selected],fresh,count,half)
        output.extend(built)
        records.append((c,tuple(rows[i][0] for i in witness),marked))
    return output, records


def expensive_boundary(model, bit_budget):
    """Conditional expectation on full local factors, followed by exact named completion."""
    factors = local_tables(model,bit_budget)
    adjacent = defaultdict(list)
    for f in factors.values():
        for p in f.sites:
            adjacent[p].append(f)
    pins = {}
    for p in sorted(model.pivots):
        gains = [Fraction(0),Fraction(0)]
        for f in adjacent[p]:
            fixed = [(j,pins[v]) for j,v in enumerate(f.sites) if v in pins]
            pos = f.sites.index(p)
            totals = [0,0]
            for bits,cost in f.costs.items():
                if all(bits[j] == b for j,b in fixed):
                    totals[bits[pos]] += cost
            denominator = 1 << (len(f.sites)-len(fixed)-1)
            for b in (0,1):
                gains[b] += Fraction(totals[b],denominator)
        pins[p] = int(gains[1] > gains[0])
    cost,word = model.complete_pivots(pins,bit_budget)
    return pins,cost,word


def expose_failed_rows(clauses, bit_budget, mark_count=None, *, half=15):
    model = ExteriorComponents(clauses,half)
    if not distinct_component_slots(model):
        raise ValueError("the compact gap construction requires distinct component slots")
    pins,cost,word = expensive_boundary(model,bit_budget)
    total = len(model.rows)//2**18 if mark_count is None else mark_count
    if not isinstance(total,int) or not 0 <= total <= cost:
        raise ValueError("the marking budget exceeds the number of certified failed rows")
    fresh = 1+max((abs(v) for row in model.rows for v in row),default=0)
    result, triple_pins = [], []
    for row in model.rows:
        if len(triple_pins) < total and all(word[abs(v)] == int(v < 0) for v in row):
            built,marked,fresh = subdivided_row(row,fresh,3,half)
            result.extend(built)
            triple_pins.append(marked)
        else:
            result.append(row)
    return result,pins,cost,triple_pins
