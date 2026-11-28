"""Correct the wildcard-cycle reference under the full physical parity evidence."""

from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from random import SystemRandom

from affine_path_uniform_filter import guarded
from affine_physical_xor_path import from_affine_clauses, sites
from compressing_native_right_extension_messages import reduce_equations
from guarded_quartet_physical_path import PhysicalPacketPath
from isolated_spacer_remainders import blind_weight, color_factor, covered, valid_tiles
from known_parent_xor_gas import BITS, WeightedGas, chart_factors, chart_selector
from passive_packet_perfect_sample import coin
from reading_one_affine_path_syndrome import evidence
from sampler_local_views import mgg_edges
from wildcard_guard_sources import WildcardSource, wildcard_rows
from xor_output_pin_resets import ordered_path


class TiledChart:
    def __init__(self, path, phase, source, reference):
        self.path, self.phase, self.source, self.reference = path, phase, source, reference
        st = path.stage
        self.n, self.length = st.base.n, len(st.base.letters)
        self.end = self.n+4*self.length
        self.probes = tuple(st.base.groups[g].kind == 'probe' for g, _ in st.base.letters)
        self.demand = st.base.demand_after
        self.gas = self.build_gas()

    def split(self, component):
        selectors = frozenset(v for v in component if v < self.n)
        tiles = [divmod(v-self.n, 4) for v in component if self.n <= v < self.end]
        defects = {v-self.end for v in component if v >= self.end}
        native = selectors.union(self.n+j for tile in tiles if tile[1] for j in covered(self.length, tile))
        edges = sorted({i for v in native for i in self.path.stage.at[v] if i < self.path.width})
        return selectors, tiles, defects, native, edges

    def build_gas(self):
        st, src = self.path.stage, self.source
        grid = min(st.base.penalty, F(1, 2**96)) if self.n == 1 else st.base.penalty
        rates = [grid]*self.n + [st.theta, st.theta/32, st.theta**2, st.theta**3]*self.length
        rates.extend(src.defect_rates)
        buckets = defaultdict(set)
        resources = []
        for v in range(len(rates)):
            read = set()
            if v < self.end:
                _, tiles, _, native, edges = self.split((v,))
                for u in native:
                    read.update(('physical', i) for i in st.at[u])
                    read.update(('parent', j) for j in st.by_vertex[u])
                for e in edges:
                    read.update(src.dependencies(e))
                for tile in tiles:
                    for j in covered(self.length, tile):
                        read.update((('ring', j), ('ring', (j+1) % self.length)))
            else:
                i = v-self.end
                read.update((('cell', i), ('cycle', i), ('cycle', (i-1) % len(src.defect_rates))))
            resources.append(read)
            for key in read:
                buckets[key].add(v)
        ports = [set().union(*(buckets[key] for key in read))-{v} for v, read in enumerate(resources)]
        return WeightedGas(ports, rates, self.activity, lambda c, rng: self.trial(c, rng) is not None)

    def floor(self, j):
        return blind_weight(self.probes[j], self.probes[(j+1) % self.length], j == self.demand)

    def native_coefficient(self, stage, selectors, tiles):
        theta = stage.theta
        live = selectors.union(self.n+j for tile in tiles if tile[1] >= 2 for j in covered(self.length, tile))
        fixed = prod(theta*self.floor(j) for j, k in tiles if k == 0)
        singles = [j for j, k in tiles if k == 1]
        total = F(0)
        for flags in product(BITS, repeat=len(singles)):
            marked = live.union(self.n+j for j, on in zip(singles, flags) if on)
            factor = prod(-theta*self.floor(j) for j, on in zip(singles, flags) if not on)
            total += factor*stage.activity(self.phase, marked)
        return fixed*total

    def activity(self, component):
        selectors, tiles, defects, native, edges = self.split(component)
        if 2*len(selectors) > self.n or not valid_tiles(self.length, tiles):
            return F(0)
        total = F(0)
        for p, _, word, residual in self.source.projected(edges, defects):
            stage = self.path.clamped(edges, word)
            total += p*residual*self.native_coefficient(stage, selectors, tiles)
        return total*prod(self.source.defect_rates[i] for i in defects)

    def trial(self, component, rng):
        selectors, tiles, defects, native, edges = self.split(component)
        if 2*len(selectors) > self.n or not valid_tiles(self.length, tiles):
            return None
        _, labels, word, residual = next(self.source.projected(edges, defects, rng))
        if not coin(residual, rng):
            return None
        st = self.path.clamped(edges, word)
        tau, _, blocks, parents, lefts = st.local(self.phase, native)
        h = st.pins | st.draw_reference(self.phase, parents, rng)
        isolated = st.local_ratio(self.phase, tau, blocks, h, {}, ())
        if not coin(isolated/st.base.penalty**len(selectors), rng):
            return None
        controls = {}
        needed = set(lefts)
        for i in blocks:
            words = st.block_words(i, st.tables(i, tau, h, {}, ()), rng)
            for g, w in words.items():
                bits = st.parent_group(g, h).controls(tau, w)
                for j, slot in st.base.positions[g]:
                    if j in needed:
                        controls[j] = bits[slot]
        color = color_factor(self.length, tiles, controls, self.probes, self.demand)
        return labels if coin(color*32**sum(k == 1 for _, k in tiles), rng) else None


class WildcardPhysicalPath:
    clamped = PhysicalPacketPath.clamped
    edge_reference = PhysicalPacketPath.edge_reference

    def __init__(self, local, source_factory, accepts):
        self.local, self.stage = local, local.stage
        self.width = len(self.stage.edge_groups)
        self._edge_reference = lru_cache(maxsize=10*self.width)(self.edge_reference)
        self.accepts = accepts
        self.charts = []
        for b, y in product(BITS, repeat=2):
            source, mass = source_factory(b, y)
            self.charts.append(TiledChart(self, b, source, mass))

    def count_interval(self, precision, switch=None):
        tolerance = F(precision)
        if not 0 < tolerance <= 1 or switch not in (None, 0, 1):
            raise ValueError("invalid relative accuracy or switch")
        n, edges = self.stage.base.n, range(self.width)
        if n > 1 and tolerance < F(4, 1 << n):
            total = sum(self.clamped(edges, w).exact_count() for w in range(1 << self.width)
                        if self.accepts(w, switch))
            return total, total
        lo = hi = 0
        for ch in self.charts:
            if switch is not None and ch.source.switch != switch:
                continue
            a = b = ch.reference
            for _, _, left, right in chart_factors(ch.gas, tolerance/(8*len(ch.gas.host))):
                a *= left
                b *= right
            lo += a
            hi += b
        retained = 1 if n == 1 else 1-F(1, 1 << n)
        return self.stage.scale*lo*retained, self.stage.scale*hi

    def atom_probability(self, parents, completion, precision):
        word = sum((sum(completion[1][g][0] for g in gs) % 2) << j
                   for j, gs in enumerate(self.stage.edge_groups))
        if not self.accepts(word, None):
            return F(0), F(0)
        weight = self.stage.atom_weight(parents, completion)
        low, high = self.count_interval(precision)
        return F(weight, high), min(F(1), F(weight, low))

    def prepare_sampler(self):
        choose = chart_selector([c.gas for c in self.charts], [c.reference for c in self.charts])

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                chart = self.charts[choose(rng)]
                parts = chart.gas.sample(chart.gas.host, rng)
                physical = {v for c in parts for v in c if v < chart.n}
                tau, _ = self.stage.base.objects(chart.phase, physical)
                if chart.phase == int(2*sum(tau) > chart.n):
                    break
            old, helpers = {}, {}
            for c in parts:
                keep = chart.trial(c, rng)
                while keep is None:
                    keep = chart.trial(c, rng)
                old.update(keep[0])
                helpers.update(keep[1])
            word = chart.source.finish(old, helpers, rng)
            if not self.accepts(word, chart.source.switch):
                raise ArithmeticError("marked decoding left the supplied affine observations")
            final = self.clamped(range(self.width), word).prepare_full_sampler()
            return self.local.body.named_draw(*final(rng))
        return draw


def recognize_wildcard(trajectory, basis):
    """Identify the registered graph, signing and traversal by their affine observations."""
    k = len(trajectory)
    if set(trajectory) != set(range(k)):
        raise ValueError("expected the physical edge order of a path")
    m, rem = divmod(32*k, 455)
    side = (12+isqrt(144+100*m))//50
    if rem or m % 32 or 25*side**2-12*side != m or side < 4 or side % 4:
        raise ValueError("unrecognized wildcard expander path length")
    edges = sorted({tuple(sorted(e)) for e in mgg_edges(side)})
    n, calibration = side**2, m//32
    for yes in (False, True):
        guards = guarded(wildcard_rows(n, edges, yes), 3*n, calibration)
        checks = evidence(guards)
        for order in (trajectory, trajectory[::-1]):
            matrix = [(sum(1 << order[j] for j in sites(mask)), rhs) for mask, rhs in checks]
            if reduce_equations(matrix) == basis:
                return n, edges, yes, calibration, order
    raise ValueError("the observations do not match either wildcard sign family")


def from_wildcard_clauses(clauses, spacer, demand_after, equations, parent_pins=None, demand_step=None):
    """Start from the unsigned physical clauses and affine equations on named path edges."""
    target = from_affine_clauses(clauses, spacer, demand_after, {}, equations, parent_pins, demand_step)
    st = target.local.stage
    k = len(st.edge_groups)
    if not target.system.consistent or any(st.base.groups[g].table[0] for gs in st.edge_groups for g in gs):
        raise ValueError("expected feasible observations on an unsigned path")
    by_edge = {st.scopes[i]: i for i in range(k)}
    walk = ordered_path(st.count, by_edge)
    trajectory = tuple(by_edge[tuple(sorted(pair))] for pair in zip(walk, walk[1:]))
    n, edges, yes, calibration, order = recognize_wildcard(trajectory, target.system.basis)

    def make(b, y):
        lam = st.base.penalty
        p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
        even = (1+(1-2*p)**24)/2
        odds = (1-even)/even
        source = WildcardSource(n, edges, yes, y, odds**4, calibration, order)
        return source, st.source.reference(b)*even**k*odds**(3*len(source.guards))*source.empty

    return WildcardPhysicalPath(target.local, make, lambda w, y: target.system.accepts(w) and
                                (y is None or 1-((w >> order[0]) & 1) == y))
