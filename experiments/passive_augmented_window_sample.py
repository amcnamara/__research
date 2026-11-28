"""Sampler on the proper doubled window frontend at the original compiler strengths."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, prod
from random import Random, SystemRandom
from unittest.mock import patch

from bounded_activity_chart_choice import choose_chart, partition_bounds
from check_passive_packet_sample import components
from full_packet_expander_sample import ACTIVITY_BOUND, PacketChart
from interior_selector_marginal import IDENTITY, W, bridge, mul, power, private, trace_chain
from passive_packet_perfect_sample import Block, PacketRing, coin, perfect_gas
from sampler_local_views import mgg_edges
from short_port_log_odds_window import port_window
from two_block_raw_spin_search import private_ports


def square_side(n):
    return isqrt(n - 1) + 1


class AugmentedWindowRing(PacketRing):
    """Use from_frontend for the complete reduction. Its first-copy ports stay free."""

    def __init__(self, old_n, clauses, first_sites, cold, window, repeat, coupling, spacer):
        if repeat < 2 or min(coupling, spacer) < 1:
            raise ValueError("positive lengths and a nonempty field packet are required")
        if len(set(first_sites)) != len(cold) or len(first_sites) != len(cold):
            raise ValueError("each first port needs exactly one endpoint value")
        if not window or len(set(window)) != len(window) or not set(window) <= set(first_sites):
            raise ValueError("window sites must be distinct first-copy ports")
        if any(not 0 <= v < old_n for v in first_sites) or any(x not in (0, 1) for x in cold):
            raise ValueError("invalid first-copy pin data")
        endpoint = dict(zip(first_sites, cold))
        if any(endpoint[v] for v in window):
            raise ValueError("the cold endpoint has zeros on the window")
        self.repeat, self.coupling, self.spacer = repeat, coupling, spacer
        self.selector_side = square_side(old_n + len(clauses))
        self.N = self.selector_side**2
        side = square_side(len(window))
        self.n = old_n + side**2 - len(window)
        self.window = tuple(window) + tuple(range(old_n, self.n))
        self.cut_start = self.n + self.N
        self.floor = W**spacer - 1
        self.closed = [[self.floor]*3 for _ in range(3)]
        self.opened = [[[3*int((i-j-d) % 3 == 0) for j in range(3)]
                        for i in range(3)] for d in range(2)]
        self.blocks = [Block("pin", (i, self.n+i)) for i in range(old_n)]
        for j, clause in enumerate(clauses):
            if not 1 <= len(clause) <= 3 or any(not 1 <= abs(v) <= old_n for v in clause):
                raise ValueError("expected width-one to width-three signed source clauses")
            row = tuple(clause) + (clause[-1],)*(3-len(clause))
            vals = tuple(abs(v)-1 for v in row) + (self.n+old_n+j,)
            self.blocks.append(Block("clause", vals, negative=tuple(v < 0 for v in row)))
        self.blocks.extend(Block("reward", (self.n+j,)) for j in range(self.N))
        self.blocks.extend(Block("equality", (self.n+i, self.n+j))
                           for i, j in mgg_edges(self.selector_side))
        real_window = set(window)
        self.blocks.extend(Block("outside_one" if endpoint[v] else "outside_zero", (v,))
                           for v in first_sites if v not in real_window)
        self.blocks.extend(Block("field", (v,)) for v in window)
        self.blocks.extend(Block("equality", (self.window[i], self.window[j]))
                           for i, j in mgg_edges(side))
        self.blocks.append(Block("probe", (self.n,)))
        graph = [set() for _ in range(self.cut_start + len(self.blocks))]
        for j, block in enumerate(self.blocks):
            clique = {*block.sites, self.cut_start+j, self.cut_start+(j-1) % len(self.blocks)}
            for v in clique:
                graph[v].update(clique-{v})
        self.ports = tuple(tuple(sorted(row)) for row in graph)
        if max(map(len, self.ports)) > 64:
            raise ValueError("this packet host exceeds the certified degree")
        outside_ones = frozenset(v for v, x in endpoint.items() if x)
        window_set = frozenset(self.window)
        self.charts = []
        for b in range(2):
            center = outside_ones | (window_set if b else frozenset())
            chart = PacketChart(self, False, center)
            chart.caps.append((window_set, b == 0))
            self.charts.append(chart)
        self.large_no_certificate = False

    @classmethod
    def from_frontend(cls, rows, repeat, coupling, spacer):
        """rows must be a proper, gauged legal gap frontend with occurrence at most 8."""
        if not rows or any(len(row) != 3 or len({abs(v) for v in row}) != 3
                           or 0 in row for row in rows):
            raise ValueError("expected proper ternary frontend")
        usage = Counter(abs(v) for row in rows for v in row)
        degree = max(usage.values())
        if degree > 8:
            raise ValueError("old maximum occurrence exceeds eight")
        names = {v: j+1 for j, v in enumerate(sorted(usage))}
        rows = [tuple(names[abs(v)]*(1 if v > 0 else -1) for v in row) for row in rows]
        n0 = len(usage)
        one, owners = private_ports(rows, n0)
        width = n0 + len(owners)
        clauses = one + [tuple(v+width if v > 0 else v-width for v in row) for row in one]
        count = square_side(2*width + len(clauses))**2
        masks = port_window(rows, count, repeat)
        window = tuple(n0+j-1 for j in masks["flips"])
        ring = cls(2*width, clauses, range(n0, width), masks["cold_ports"], window,
                   repeat, coupling, spacer)
        # kappa < a; failure of either eventual size test costs only a finite regime
        # at each legal fixed compiler triple. On it sample by direct enumeration.
        ring.large_no_certificate = count <= 28*len(rows) and count >= 2*repeat*degree
        return ring

    @lru_cache(maxsize=16)
    def local_tables(self, kind, values):
        if kind not in ("field", "outside_zero", "outside_one"):
            return super().local_tables(kind, values)
        length = 15*self.repeat//16 if kind == "field" else 3*self.repeat
        value = values[0] ^ (kind == "outside_zero")
        edge = private(value)
        tab = mul(power(mul(edge, bridge(self.spacer)), length-1), edge)
        return [(value,)*length], [tab]

    def sample_passive(self, rng=None):
        """Exact conditional on passive original selectors; keep all window sectors."""
        rng = SystemRandom() if rng is None else rng
        weights = [chart.empty_mass for chart in self.charts]
        callbacks = [chart.activity for chart in self.charts]
        while True:
            chart = self.charts[choose_chart(self.ports, callbacks, weights, rng)]
            gas = perfect_gas(self.ports, chart.activity, ACTIVITY_BOUND, rng)
            marks = frozenset().union(*gas)
            if chart.canonical(marks):
                word = frozenset(i for i in marks ^ chart.center if i < self.cut_start)
                return self.complete(word, rng)

    def sector_weights(self, only_active=False):
        """Original selector sector, Boolean word and full physical mass, with no open marks."""
        for raw in product(range(2), repeat=self.cut_start):
            active = 2*sum(raw[self.n:]) > self.N
            if active or not only_active:
                word = frozenset(i for i, x in enumerate(raw) if x)
                yield active, word, self.mass(word, summed_cuts=True)

    def enumerate_sample(self, rng, total, only_active=False):
        draw = rng.randrange(total)
        for _, word, weight in self.sector_weights(only_active):
            if draw < weight:
                return self.complete(word, rng)
            draw -= weight
        raise AssertionError("positive normalized sector was exhausted")

    def weight_bounds(self, epsilon, *, full_on_no=False):
        """Relative enclosure in ring.mass units; the optional full guarantee assumes NO."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative precision must lie in (0,1]")
        tiny = F(1, 1 << self.N)
        if not self.large_no_certificate or epsilon < 8*tiny:
            value = sum(z for active, _, z in self.sector_weights() if full_on_no or not active)
            return value, value
        graph = tuple(frozenset(row) for row in self.ports)
        prefactors = sum(chart.empty_mass for chart in self.charts)
        budget = 0
        while True:
            # The discarded canonical mass is bounded in units of each empty chart.
            lo, hi = -2*tiny*prefactors, 0
            for chart in self.charts:
                a, b = partition_bounds(graph, chart.activity, budget)
                lo += chart.empty_mass*a
                hi += chart.empty_mass*b
            if full_on_no:
                hi /= 1-tiny**4
            if lo > 0 and hi <= (1+epsilon)*lo:
                return lo, hi
            budget += 1

    def sample(self, rng=None):
        """Uniform expected-polynomial algorithm, guaranteed exact on the gap-NO image."""
        rng = SystemRandom() if rng is None else rng
        if not self.large_no_certificate:
            return self.enumerate_sample(rng, sum(z for _, _, z in self.sector_weights()))
        eps = F(1, 1 << (4*self.N))
        if coin(eps, rng):
            totals = [0, 0]
            for sector, _, weight in self.sector_weights():
                totals[sector] += weight
            active_coin = min(F(1), F(totals[1], sum(totals))/eps)
            if coin(active_coin, rng):
                return self.enumerate_sample(rng, totals[1], only_active=True)
        return self.sample_passive(rng)


def restricted_endpoint_control(r, actuals):
    old = PacketRing.from_clauses(3, [(1, -2, 3)], 2, 1, 1)
    old_sectors = {}
    augmented = [[0, 0] for _ in range(2)]
    exact_endpoints = [0, 0]
    for word in actuals:
        old_raw = frozenset(v for v in word if v < old.n)
        selectors = {v-r.n for v in word if r.n <= v < r.cut_start}
        active = 2*len(selectors) > r.N
        old_word = old_raw | {v+old.n for v in selectors}
        if old_word not in old_sectors:
            old_sectors[old_word] = old.mass(old_word, summed_cuts=True)
        new_bits = len(word.intersection(r.window))
        phase = int(2*new_bits > len(r.window))
        value = r.mass(word, summed_cuts=True)
        augmented[phase][active] += value
        if not active and {v for v in word if v < r.n} == r.charts[phase].center:
            exact_endpoints[phase] += value
    totals = {}
    for word, value in old_sectors.items():
        raw = frozenset(v for v in word if v < old.n)
        active = 2*sum(v >= old.n for v in word) > old.N
        totals.setdefault(raw, [0, 0])[active] += value
    new_start = len(old.blocks)-1  # new segment immediately precedes the probe
    prior = {}
    numerators = [0, 0]
    for vals in product(range(2), repeat=r.n):
        raw = frozenset(i for i, x in enumerate(vals) if x)
        table = IDENTITY
        for j, block in enumerate(r.blocks[new_start:-1]):
            _, options = r.local_tables(block.kind, block.control_values(raw))
            assert len(options) == 1
            if j:
                table = mul(table, bridge(1))
            table = mul(table, options[0])
        prior[raw] = sum(map(sum, table))
        endpoint = int(2*len(raw.intersection(r.window)) > len(r.window))
        numerators[endpoint] += prior[raw]*totals[frozenset(v for v in raw if v < old.n)][1]
    span = F(r.floor+3, r.floor)**3
    for b, chart in enumerate(r.charts):
        ref = chart.center
        denominator = totals[frozenset(v for v in ref if v < old.n)][0]*prior[ref]
        actual = F(augmented[b][1], exact_endpoints[b])
        detached = F(numerators[b], denominator)
        assert detached/span <= actual <= detached*span


def finite_no_budget():
    lam = F(1, 1 << 96)
    assert F(41, 10) < F(1 << 3) and (1+8*lam)**4 < 2
    assert 128*lam**3 <= 8*lam
    assert 3+1+1-24+1 < -4  # active-volume, splice, defect entropy, gap and endpoint excess
    # These eight proper clauses forbid every ordinary ternary truth word once.
    rows = list(product((-1, 1), (-2, 2), (-3, 3)))
    for word in product(range(2), repeat=3):
        assert sum(not any(word[abs(v)-1] == (v > 0) for v in row) for row in rows) == 1
    ring = AugmentedWindowRing.from_frontend(rows, 1775*21504, 20, 4)
    assert len(ring.window) >= 1 and max(map(len, ring.ports)) <= 59


def check():
    # Small ring has one old gate with mixed raw signs, two real window bits,
    # two padding bits, and an outside port whose prescribed value is one.
    r = AugmentedWindowRing(3, [(1, -2, 3)], (0, 1, 2), (1, 0, 0), (1, 2), 2, 1, 1)
    rng = Random(415)
    endpoints = [c.empty_mass for c in r.charts]
    assert endpoints[0] != endpoints[1]
    totals, actuals = [0, 0], []
    for sector, word, weight in r.sector_weights():
        totals[sector] += weight
        actuals.append(word)
        retained = [c for c in r.charts if c.canonical(c.center ^ word)]
        assert len(retained) == int(not sector)
    assert len(actuals) == 512 and min(totals) > 0
    assert r.weight_bounds(F(1, 8)) == (totals[0], totals[0])
    assert r.weight_bounds(F(1, 8), full_on_no=True) == (sum(totals), sum(totals))
    for eps in (F(1, 256), F(2, 3), F(totals[1], sum(totals))):
        p = F(totals[1], sum(totals))
        coin_heads = min(F(1), p/eps)
        assert eps*coin_heads == min(eps, p)
    parts_count = 0
    for c in r.charts:
        for _ in range(75):
            marks = frozenset(rng.sample(range(len(r.ports)), rng.randrange(2, 7)))
            parts = components(r.ports, marks)
            full = F(r.mass(c.center ^ marks), c.empty_mass)
            assert full == prod(F(r.mass(c.center ^ part), c.empty_mass) for part in parts)
            opened = frozenset(v for v in marks if v >= r.cut_start)
            assert full <= F(3, r.floor)**len(opened)*F(r.mass(c.center ^ (marks-opened)), c.empty_mass)
            parts_count += len(parts) > 1
    restricted_endpoint_control(r, actuals)
    finite_no_budget()
    # Direct microscopic transfer at four fixed words, exhaustive private bits.
    true_weights = 0
    for word in rng.sample(actuals, 4):
        tau = tuple(int(r.n+j in word) for j in range(r.N))
        raw = tuple(int(i in word) for i in range(r.n))
        controls = [block.control_values(word) for block in r.blocks]
        direct = 0
        for aux in product(range(2), repeat=1+r.N):
            controls_flat = []
            for block, vals in zip(r.blocks, controls):
                kind = block.kind
                if kind == "outside_one":
                    local = (raw[0],)*6
                elif kind == "field":
                    local = (int(block.sites[0] in word),)
                elif kind == "probe":
                    local = (tau[0],)
                else:
                    index = aux[0] if kind == "clause" else (
                        aux[1+block.sites[0]-r.n] if kind == "reward" else 0)
                    local = block.options(vals, 2, 1)[index]
                controls_flat.extend((v, kind == "probe") for v in local)
            direct += trace_chain([mul(private(v, probe), bridge(1, int(probe)))
                                   for v, probe in controls_flat])
            true_weights += 1
        assert direct == r.mass(word, summed_cuts=True)
    raw, tau, aux, colors = r.sample(rng)
    assert len(raw) == 5 and len(tau) == 4 and len(aux) == 5 and len(colors) > 100
    # Exercise completion at either original-passive chart, given its empty gas draw.
    for b in (0, 1):
        with patch(__name__ + ".choose_chart", return_value=b), patch(
                __name__ + ".perfect_gas", return_value=()):
            raw, tau, aux, colors = r.sample_passive(rng)
        assert tuple(int(i in r.charts[b].center) for i in range(r.n)) == raw
        assert not any(tau) and len(aux) == 5 and len(colors) > 100
    # Exercise the normal frontend with eight occurrences at each of three old
    # variables. Construct geometry only: the legal repetitions are enormous.
    printed = AugmentedWindowRing.from_frontend([(1, 2, 3)]*8, 1775*21504, 20, 4)
    degree = max(map(len, printed.ports))
    assert 48 < degree <= 59
    print(f"{len(actuals)} augmented raw/selector cells, {parts_count} disconnected chart "
          f"factorizations, {true_weights} microscopic private assignments, one full finite "
          f"draw, two restricted splice ratios and two conditional completions; "
          f"the degree-eight frontend gives host degree {degree}.")


if __name__ == "__main__":
    check()
