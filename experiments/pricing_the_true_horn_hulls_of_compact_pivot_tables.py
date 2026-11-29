"""Evaluate the least meet-closed extension, choose a pivot gauge, and score a full native word."""

from collections import defaultdict
from dataclasses import dataclass

from conditional_implication_moments import solve_gf2
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents
from switching_the_total_loss_of_pivot_tables import local_tables


def mask_of(bits):
    return sum(bit << i for i, bit in enumerate(bits))


class OrientedHull:
    def __init__(self, costs, gauge):
        self.costs = costs
        self.gauge = gauge
        size = len(costs)
        if not size or size & (size-1) or not 0 <= gauge < size:
            raise ValueError("a full Boolean cost table and a local gauge are required")
        common = [None] * size
        for mask, value in enumerate(costs):
            if value == 0:
                oriented = mask ^ gauge
                common[oriented] = oriented
        for i in range(size.bit_length()-1):
            bit = 1 << i
            for mask in range(size):
                if mask & bit:
                    continue
                other = common[mask | bit]
                if other is not None:
                    common[mask] = other if common[mask] is None else common[mask] & other
        self.common = common
        self.worst = max((costs[a ^ gauge] for a, value in enumerate(common) if a == value), default=0)

    def witnesses(self, original):
        target = original ^ self.gauge
        if self.common[target] != target:
            raise ValueError("the named boundary is outside this Horn hull")
        chosen = []
        meet = len(self.costs)-1
        for word, cost in enumerate(self.costs):
            oriented = word ^ self.gauge
            if cost or target & ~oriented:
                continue
            if not chosen or meet & oriented != meet:
                chosen.append(word)
                meet &= oriented
            if meet == target:
                return tuple(chosen)
        raise ArithmeticError("a stored meet had no attaining list")


def conditional_gauge(tables, pivots):
    """Derandomize the exact local prices averaged over uniform independent pivot bits."""
    factors = {}
    touching = defaultdict(list)
    for c, (sites, costs) in tables.items():
        prices = [OrientedHull(costs, gauge).worst for gauge in range(len(costs))]
        # Maintain only the masks still extending the current global prefix.
        factors[c] = (prices, list(range(len(costs))))
        for i, p in enumerate(sites):
            touching[p].append((c, 1 << i))
    gauge = {}
    for p in sorted(pivots):
        rows = touching[p]
        scale = max((len(factors[c][1]) for c, _ in rows), default=1)
        delta = 0
        for c, bit in rows:
            prices, masks = factors[c]
            delta += (scale // len(masks)) * sum(prices[a] if a & bit else -prices[a] for a in masks)
        choice = int(delta < 0)
        gauge[p] = choice
        for c, bit in rows:
            prices, masks = factors[c]
            factors[c] = (prices, [a for a in masks if bool(a & bit) == choice])
    return gauge


def corner_gauge(tables, pivots):
    """Recognize groups of four parity corners or two corners with a private releasing bit."""
    groups = defaultdict(list)
    scopes = defaultdict(set)
    for sites, costs in tables.values():
        if len(sites) != 3 or sum(costs) != 1:
            return None
        groups[sites].append(costs.index(1))
        for p in sites:
            scopes[p].add(sites)
    names = sorted(pivots)
    index = {p:i for i,p in enumerate(names)}
    if groups and all(len(corners) == 4 for corners in groups.values()):
        equations = []
        for sites, corners in groups.items():
            rhs = corners[0].bit_count() % 2
            if set(corners) != {v for v in range(8) if v.bit_count() % 2 == rhs}:
                return None
            equations.append((sum(1 << index[p] for p in sites), rhs))
        solution = solve_gf2(equations)
        return None if solution is None else {p:(solution >> i) & 1 for p, i in index.items()}
    edges = []
    gauge = {}
    flags = set()
    for sites, corners in groups.items():
        if len(corners) != 2:
            return None
        a, b = corners
        different = a ^ b
        if different.bit_count() != 2:
            return None
        i = (7 ^ different).bit_length()-1
        private = sites[i]
        if len(scopes[private]) != 1:
            return None
        flags.add(private)
        gauge[private] = 1 ^ ((a >> i) & 1)
        j,k = [t for t in range(3) if t != i]
        wrong = ((a >> j) ^ (a >> k)) & 1
        edges.append((sites[j], sites[k], wrong))
    for p in sorted(pivots - flags):
        costs = [0, 0]
        for a,b,wrong in edges:
            if p not in (a,b):
                continue
            other = b if p == a else a
            if other in gauge:
                costs[gauge[other] ^ wrong] += 1
        gauge[p] = int(costs[1] < costs[0])
    return gauge


@dataclass
class PricedHornWord:
    gauge: dict
    prices: dict
    active_omitted: int
    loss: int | None
    word: dict | None


def priced_horn_word(clauses, bit_budget, *, gauge=None, omit=(), half=15):
    model = ExteriorComponents(clauses, half)
    dropped = frozenset(omit)
    if not dropped <= model.sites.keys():
        raise ValueError("an omission must name an observed component")
    tables = {}
    for c, f in local_tables(model, bit_budget).items():
        if c in dropped:
            continue
        costs = [0] * len(f.costs)
        for bits, value in f.costs.items():
            costs[mask_of(bits)] = value
        tables[c] = (f.sites, costs)
    if gauge is None:
        gauge = corner_gauge(tables, model.pivots)
        if gauge is None:
            gauge = conditional_gauge(tables, model.pivots)
    if set(gauge) != model.pivots or any(bit not in (0,1) for bit in gauge.values()):
        raise ValueError("one gauge bit is required for each measured pivot")
    hulls = {c:OrientedHull(costs, mask_of(gauge[p] for p in sites)) for c,(sites,costs) in tables.items()}
    prices = {c:h.worst for c,h in hulls.items()}
    ones = set()
    while True:
        size = len(ones)
        for c,(sites, _) in tables.items():
            mask = mask_of(p in ones for p in sites)
            forced = hulls[c].common[mask]
            if forced is None:
                return PricedHornWord(gauge, prices, 0, None, None)
            ones.update(p for i,p in enumerate(sites) if forced >> i & 1)
        if len(ones) == size:
            break
    pins = {p:bit ^ (p in ones) for p,bit in gauge.items()}
    cost, word = model.complete_pivots(pins, bit_budget)
    active = sum(pins[abs(p)] == (p < 0) for c in dropped for p,_,_ in model.by_component[c])
    if 4*cost > 4*sum(prices.values()) + active:
        raise ArithmeticError("the priced meet hull failed its original loss certificate")
    return PricedHornWord(gauge, prices, active, cost, word)


def native_priced_horn_word(printed, bit_budget, *, half=15):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, names = recover_printed_junctions(printed)
    result = priced_horn_word(rows, bit_budget, half=half)
    full = None if result.word is None else _physical_word(printed, rows, decorated, names, result.word, result.loss)
    return result, full
