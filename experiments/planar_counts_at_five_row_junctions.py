"""Cold native counts from signed source triples in the five-row junction encoding."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, prod

import networkx as nx

from check_sat_loss_at_five_row_junctions import clause_weight
from minimizing_planar_fano_bands import layered_bags
from planar_cold_clause_partition import COLD, pack_couplings, planar_augmentation, unpack_eighths


@lru_cache(maxsize=2)
def native_weights(decorated):
    values = [clause_weight((1,)*k + (0,)*(3-k), COLD, decorated) for k in range(4)]
    common = lcm(*(v.denominator for v in values))
    return tuple(int(v*common) for v in values), common


def source_scopes(clauses):
    scopes = defaultdict(Counter)
    for clause in clauses:
        if len(clause) != 3 or any(type(v) is not int or v == 0 for v in clause):
            raise ValueError("expected three signed nonzero variable names")
        row = sorted(clause, key=abs)
        scope = tuple(map(abs, row))
        if len(set(scope)) < 3:
            raise ValueError("source triples must have three distinct sites")
        frame = sum((v < 0) << i for i, v in enumerate(row))
        scopes[scope][frame] += 1
    if not scopes:
        raise ValueError("the source must contain a clause")
    return scopes


def sign_characters(scopes):
    terms = Counter()
    for scope, frames in scopes.items():
        for mask in range(8):
            sites = tuple(v for i, v in enumerate(scope) if mask >> i & 1)
            terms[sites] += sum(n*(-1)**((mask & f).bit_count()) for f, n in frames.items())
    return {sites: a for sites, a in terms.items() if a}


def pair_histogram(names, terms):
    """Count spin words jointly by the field score and pair score, including their signs."""
    width = sum(abs(a) for sites, a in terms.items() if len(sites) == 1)
    radix = 2*width + 1
    edges = {(0, sites[0]): a for sites, a in terms.items() if len(sites) == 1}
    edges.update({sites: radix*a for sites, a in terms.items() if len(sites) == 2})
    graph = nx.Graph()
    graph.add_edges_from(edges)
    if not nx.check_planarity(graph)[0]:
        raise ValueError("the retained pair graph with its field anchor must be planar")
    free = len(set(names)-set(graph))
    orientations = sum(0 not in nodes for nodes in nx.connected_components(graph))
    total = {0: 1 << (free + orientations)}
    for block in nx.biconnected_component_edges(graph):
        couplings = {tuple(sorted(edge)): edges[tuple(sorted(edge))] for edge in block}
        order, joins, _ = planar_augmentation(couplings)
        vertices = {v for edge in order for v in edge}
        digit, ceiling, unit, degree, weights = pack_couplings(0, couplings, order, len(vertices))
        packed = joins.mass(weights) if joins else F(sum(weights[0]))
        local = unpack_eighths(packed, digit, ceiling, unit, degree+1, 1)
        combined = Counter()
        for x, n in total.items():
            for y, m in local.items():
                combined[x+y] += n*m
        total = combined
    result = {}
    for value, n in total.items():
        field = (value+width) % radix-width
        result[field, (value-field)//radix] = n
    return result


def truth_profile(s, a, b, c):
    numerators = (s+a+b+c, 3*s+a-b-3*c, 3*s-a-b+3*c, s-a+b-c)
    if min(numerators) < 0 or any(v % 8 for v in numerators):
        return None
    return tuple(v//8 for v in numerators)


def planar_source_bounds(clauses, decorated=False):
    """Use native rational weights and complementary words in each signed planar score bin."""
    scopes = source_scopes(clauses)
    terms = sign_characters(scopes)
    s = terms[()]
    weights, denominator = native_weights(decorated)
    names = {v for group in scopes for v in group}
    histogram = pair_histogram(names, terms)
    cubic = [a for group, a in terms.items() if len(group) == 3]
    magnitude = sum(map(abs, cubic))
    step = 2*gcd(*cubic) if cubic else 1
    start = -magnitude + (sum(cubic)+magnitude) % step
    powers = [[w**n for n in range(s+1)] for w in weights]
    lower = upper = 0
    for (a, b), count in histogram.items():
        least = greatest = None
        for c in range(start, magnitude+1, step):
            original = truth_profile(s, a, b, c)
            flipped = truth_profile(s, -a, b, -c)
            if original is None or flipped is None:
                continue
            pair = sum(prod(p[n] for p, n in zip(powers, profile)) for profile in (original, flipped))
            least = pair if least is None else min(least, pair)
            greatest = pair if greatest is None else max(greatest, pair)
        if least is None:
            raise ArithmeticError("an occupied signed bin has no integral source truth profile")
        lower += count*least
        upper += count*greatest
    scale = F(1 << s, denominator**s)  # 2^(s+1) from pads and anchor, divided by two for the pair mean.
    return (lower*scale, upper*scale), histogram, magnitude


def eliminate_band(factors, order):
    """Sum all assignments, including isolated variables, in the given bag order."""
    factors = list(factors)
    peak = 0
    for v in order:
        local = [f for f in factors if v in f[0]]
        factors = [f for f in factors if v not in f[0]]
        other = tuple(sorted({w for scope, _ in local for w in scope}-{v}))
        sites = other + (v,)
        peak = max(peak, len(sites))
        indexed = [(tuple(sites.index(w) for w in scope), table) for scope, table in local]
        summed = [0]*(1 << len(other))
        for x in range(1 << len(sites)):
            value = 1
            for positions, table in indexed:
                local_mask = sum(((x >> pos) & 1) << j for j, pos in enumerate(positions))
                value *= table[local_mask]
            summed[x % len(summed)] += value
        factors.append((other, summed))
    if any(scope for scope, _ in factors):
        raise ArithmeticError("the elimination order did not cover the band")
    return prod(table[0] for _, table in factors), peak


def band_source_bounds(clauses, decorated=False, period=15, *, precut=()):
    """Price supplied whole-scope cuts, then cut the cheapest layer boundary of each component."""
    if type(period) is not int or period < 1:
        raise ValueError("the band period must be a positive integer")
    scopes = source_scopes(clauses)
    s = sum(sum(frames.values()) for frames in scopes.values())
    weights, denominator = native_weights(decorated)
    tables = {sites: tuple(prod(weights[(word ^ f).bit_count()]**n for f, n in frames.items())
                           for word in range(8)) for sites, frames in scopes.items()}
    precut = {tuple(sorted(scope)) for scope in precut}
    if not precut <= scopes.keys():
        raise ValueError("a supplied cut must name an original source scope")
    lower = prod(min(tables[scope]) for scope in precut)
    upper = prod(max(tables[scope]) for scope in precut)
    cut_count = sum(sum(scopes[scope].values()) for scope in precut)
    peak = 0
    graph = nx.Graph()
    graph.add_nodes_from(v for sites in scopes for v in sites)
    retained = tuple(sites for sites in scopes if sites not in precut)
    for sites in retained:
        graph.add_edges_from(combinations(sites, 2))
    for component in nx.connected_components(graph):
        depth, bags, visit = layered_bags(graph.subgraph(component), min(component))
        local = [sites for sites in retained if sites[0] in component]
        ratios = [F(1)]*period
        crossing = {}
        for sites in local:
            levels = [depth[v] for v in sites]
            if min(levels) < max(levels):
                pos = min(levels) % period
                crossing[sites] = pos
                ratios[pos] *= F(max(tables[sites]), min(tables[sites]))
        chosen = min(range(period), key=ratios.__getitem__)
        bands = defaultdict(set)
        for v in component:
            bands[(depth[v]-chosen-1)//period].add(v)
        factors = defaultdict(list)
        for sites in local:
            values = tables[sites]
            if crossing.get(sites) == chosen:
                lower *= min(values)
                upper *= max(values)
                cut_count += sum(scopes[sites].values())
            else:
                factors[(depth[sites[0]]-chosen-1)//period].append((sites, values))
        for band, sites in bands.items():
            highest = {}
            for i in visit:
                for v in sorted(bags[i] & sites):
                    highest.setdefault(v, i)
            mass, width = eliminate_band(factors[band], reversed(highest))
            if width > 3*period:
                raise ArithmeticError("the planar layered bag bound failed")
            lower *= mass
            upper *= mass
            peak = max(peak, width)
    scale = F(1 << (s+1), denominator**s)
    return (lower*scale, upper*scale), cut_count, peak


def midpoint_log2(bounds):
    """Return the log midpoint rounded to within 1/32 bit, using integer comparisons."""
    lower, upper = bounds
    value = (lower*upper)**8
    exponent = value.numerator.bit_length()-value.denominator.bit_length()
    if value < F(2)**exponent:
        exponent -= 1
    return F(2*exponent+1, 32)
