"""Independent finite controls for physical XOR tables and the weighted-gas algorithms."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod
from random import Random
from unittest.mock import patch

from bounded_activity_chart_choice import rooted_sets
from check_passive_packet_sample import components, subsets
from interior_selector_marginal import W, bridge, mul, private, trace_chain
from known_parent_xor_gas import (BITS, COLORS, GAMMA, ROWS, DispersedRing, Group, WeightedGas,
                                 chart_factors, chart_selector, conditional_probability_interval,
                                 path_ring, scaled_coin, tree_walk)
from passive_packet_perfect_sample import coin
from sampler_local_views import mgg_edges


@cache
def letter_transfer(control, probe, kind, demand, spacer):
    if kind == "physical":
        boundary = bridge(spacer, demand)
    elif kind == "open":
        boundary = [[int((x-y-demand) % 3 == 0) for y in COLORS] for x in COLORS]
    else:
        boundary = [[1]*3 for _ in COLORS]
    return mul(private(control, probe), boundary)


def direct(ring, tau, opened, closed, atom_filter=None):
    """Literal ordered three-state trace, summed over the compatible raw and gate words."""
    total = 0
    for words in product(*(g.words for g in ring.groups)):
        if atom_filter is not None and not atom_filter(words):
            continue
        controls = [g.controls(tau, w) for g, w in zip(ring.groups, words)]
        tables = []
        for j, (g, slot) in enumerate(ring.letters):
            kind = "open" if j in opened else "closed" if j in closed else "physical"
            tables.append(letter_transfer(controls[g][slot], ring.groups[g].kind == "probe",
                                          kind, int(j == ring.demand_after), ring.spacer))
        total += trace_chain(tables)
    return total


def fixture(parents, two, write=None):
    groups = []
    blocks = []
    rng = Random(742)
    for i in range(1+two):
        choices = tuple(w for w in product(BITS, repeat=5)
                        if (i != 0 or write is None or w[0] == write)
                        and (not two or w[1:4] == (i, 1-i, i)))
        groups.append(Group("copy", tuple(range(5*i, 5*i+5)), choices, parents))
        blocks.append([(i, slot) for slot in range(21) for _ in range(2)])
    n = 5*len(blocks)+2
    letters = [letter for column in zip(*blocks) for letter in column]
    rng.shuffle(letters)
    for j in range(4):
        idx = len(groups)
        groups.append(Group("parent", (n-2+j%2,), ((),), (parents[j%2],)))
        letters.insert(2+j//2, (idx, 0))
    for direction in ((0, n-1), (n-1, 0)):
        idx = len(groups)
        groups.append(Group("equality", direction, ((),)))
        letters.insert((idx*7) % len(letters), (idx, 0))
    groups.append(Group("reward", (n-1,), ((0,), (1,))))
    letters.insert(1, (len(groups)-1, 0))
    letters.insert(15, (len(groups)-1, 0))
    groups.append(Group("probe", (0,), ((),)))
    letters.append((len(groups)-1, 0))
    return DispersedRing(n, groups, letters, len(letters)-1, 1, F(2559, 2560)**2)


def physical_controls():
    count = colors = pins = expansions = 0
    for parents in ROWS:
        for two in BITS:
            ring = fixture(parents, two)
            children = [fixture(parents, two, bit) for bit in BITS]
            m = len(ring.letters)
            sites = set(range(m))
            for tau in ((0,)*ring.n, (1,)*ring.n, tuple((v//2) % 2 for v in range(ring.n))):
                for hits in ((), (m-1,), (0, m-1), (3, 4), (1, 7, m-1)):
                    opened = set(hits)
                    value = direct(ring, tau, opened, sites-opened)
                    marked = [dict(zip(hits, c)) for c in product(COLORS, repeat=len(hits))]
                    assert sum(ring.isolated(tau, choice) for choice in marked) == value
                    child_masses = [sum(child.isolated(tau, c) for c in marked) for child in children]
                    assert sum(child_masses) == value and min(child_masses) > 0
                    count += 1
                    colors += len(marked)
                    pins += 2
                physical = direct(ring, tau, set(), set())
                assert sum(direct(child, tau, set(), set()) for child in children) == physical
                selected = {0, m-1}
                reconstructed = 0
                for opened in subsets(selected):
                    shut = selected - opened
                    reconstructed += 3**len(opened) * (W-1)**len(shut) * direct(ring, tau, opened, shut)
                assert reconstructed == physical
                expansions += 1
    return count, colors, pins, expansions


def host_controls():
    vertices = 0
    for side in range(2, 33):
        assert len(mgg_edges(side)) == 4*side**2-4*side
    for repeat, coupling in ((1, 1), (2, 3), (1, 15)):
        for layout in BITS:
            sites = list(range(144))
            Random(132+layout).shuffle(sites)
            ring = path_ring((layout, 1-layout), sites[:122], repeat, coupling, 3,
                             output_pins={0: 1, 17: 0})
            if layout:
                letters = list(ring.letters)
                Random(44).shuffle(letters)
                ring = DispersedRing(ring.n, ring.groups, letters, 2, 3, ring.penalty)
            for v, ns in enumerate(ring.ports):
                selectors = sum(u < ring.n for u in ns | {v})
                spacers = len(ns)+1-selectors
                if v < ring.n:
                    assert selectors <= 13 and spacers <= (32*coupling+44)*repeat+2
                else:
                    assert selectors <= 10 and spacers <= 84*repeat
                vertices += 1
    # Original-strength bounds are independent of the toy transfer repeats above.
    for j in (1, 15, 63, 193):
        for a in (97, 180000, 999999):
            max_lam, max_cut = F(1, 2**96), F(1, 700*a*j)
            zeta = max(84*a*max_cut+10*max_lam, ((32*j+44)*a+2)*max_cut+13*max_lam)
            assert zeta < F(1, 8)
    assert F(1, 8)/GAMMA/(1-F(1, 2)/GAMMA)**2 == F(7, 9)
    assert F(3, 16)+F(7, 9) < 1
    assert F(1, 8)/(1-F(1, 2))**2 == F(1, 2)
    a, j, spacer = 180000, 15, 4
    kappa = F(3, W**spacer-1)
    assert F(2559, 2560)**1800 < F(1, 2) and a//1800 >= 96
    assert j*F(2, 5)-5 >= 1
    d0, d1 = a*(7+8*j)+1, a*(5+16*j)+1
    assert 0 < d0*kappa < 1 and 1/(1-d0*kappa) <= F(101, 100)
    assert 0 < 2*d1*kappa < 1 and 1/(1-2*d1*kappa) <= 2
    assert (1+kappa)**2-1 <= F(1, 64*W)
    for length in (2, 3, 4):
        for demand_step in range(length):
            first, rest = bridge(1, int(demand_step == 0)), bridge(length-1, int(demand_step > 0))
            assert mul(first, rest) == [[3*x for x in row] for row in bridge(length, 1)]
    return vertices


def small_gases():
    edges = ((0, 1), (0, 4), (1, 2), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5))
    ports = [set() for _ in range(6)]
    for x, y in edges:
        ports[x].add(y)
        ports[y].add(x)
    rates = tuple(F(1, d) for d in (16, 1024, 1024, 64, 512, 128))
    gases = []
    for b in BITS:
        def activity(c, b=b):
            return prod(rates[x] for x in c) / (1 + (sum(c)+b*len(c)) % 3)

        def thin(c, rng, act=activity):
            return coin(act(c) / prod(rates[x] for x in c), rng)
        gases.append(WeightedGas(ports, rates, activity, thin))
    return gases


def ratio_controls(gases):
    ratios = roots = charts = 0
    counts = []
    for gas in gases:
        @cache
        def partition(graph):
            return sum(prod((gas.activity(c) for c in components(gas.ports, selected)), start=F(1))
                       for selected in subsets(graph))

        counts.append(partition(gas.host))
        for graph in subsets(gas.host):
            for v in graph:
                exact = partition(graph) / partition(graph-{v})
                for depth in range(5):
                    estimate = gas.ratio(graph, v, depth)
                    assert abs(estimate-exact) <= 16*gas.rates[v]*GAMMA**depth
                    ratios += 1
                for c, _ in rooted_sets(gas.ports, graph, v, len(graph)):
                    walk = tree_walk(gas.ports, v, c)
                    assert set(walk) == c and len(walk) == 2*len(c)-1
                    seen = {v}
                    prob = 2*gas.rates[v] * F(1, 2**len(c)*4**(len(c)-1))
                    for y in walk[1:]:
                        if y not in seen:
                            prob *= 8*gas.rates[y]
                            seen.add(y)
                    assert prob == prod(gas.rates[y] for y in c)
                    roots += 1
        for n in range(1, 37):
            assert comb(2*n-2, n-1)//n <= F(4**(n-1), n)
    us, accept = [], []
    for b, gas in enumerate(gases):
        m = len(gas.host)
        row = []
        local = []
        for graph, v, lo, hi in chart_factors(gas, F(1, 16*m)):
            # Cross-check this implementation's tiny-host shortcut against support enumeration.
            def z(vertices):
                return sum(prod((gas.activity(c) for c in components(gas.ports, s)), start=F(1))
                           for s in subsets(vertices))
            p = z(graph-{v}) / z(graph)
            u = (1+F(1, 8*m))/lo
            assert 1/hi <= p <= 1/lo and hi/lo <= 1+F(1, 16*m)
            assert 1/(1+F(1, 8*m))/(1+F(1, 16*m)) <= p/u <= 1-F(1, 9*m)
            row.append(u)
            local.append(p/u)
        assert min(row) < 1 < max(row)
        us.append(prod(row))
        accept.append(prod(local))
        assert accept[b] == 1/(counts[b]*us[b]) and accept[b] > F(4, 5)
    for e0, e1 in ((7, 11), (1, 2**90), (2**100, 9)):
        w0, w1 = F(e0, us[0])*accept[1], F(e1, us[1])*accept[0]
        assert w0/(w0+w1) == e0*counts[0]/(e0*counts[0]+e1*counts[1])
        charts += 1
    return ratios, roots, charts


def factory_controls():
    tested = 0
    for c, p, eta in ((F(6, 5), F(2, 3), F(1, 7)), (F(101, 100), F(49, 50), F(1, 108)),
                      (F(9, 8), F(7, 8), F(1, 72))):
        boundary = (64*eta.denominator+eta.numerator-1)//eta.numerator
        for _ in range(4):
            z = c*p
            assert z <= 1-eta
            for i in (1, 2, 7, 41):
                assert z**i == (z*z**(i-1)+z**(i+1))/(1+z)
                tested += 1
            gain = 1+eta/2
            # Check actual boundary equality at the rational exponent without rounding.
            assert (z*gain)**boundary/gain**boundary == z**boundary
            tested += 1
            boundary *= 2
            c *= gain
            eta /= 2
    # Scripted traces exercise both exits at the top, including a full second stage.
    c, eta = F(6, 5), F(1, 4)
    size = 256
    for passed in BITS:
        trace = iter([False]*(size-1) + ([True]*size+[True]*size if passed else [False]))
        with patch("known_parent_xor_gas.coin", side_effect=lambda *_: next(trace)):
            assert scaled_coin(c, lambda: True, eta, None) == bool(passed)
        assert list(trace) == []
    rng = Random(5202)
    assert scaled_coin(F(1, 2), lambda: False, F(1, 2), rng) is False
    return tested


def sampling_controls(gases):
    rng = Random(30729)
    chart_draw = chart_selector(gases, (37, 13))
    bvalues = {chart_draw(rng) for _ in range(24)}
    assert bvalues == {0, 1}
    for gas in gases:
        for _ in range(12):
            graph = frozenset(v for v in gas.host if rng.randrange(2))
            sample = gas.sample(graph, rng)
            union = frozenset().union(*sample)
            assert union <= graph and components(gas.ports, union) == sample
    # One selector means the component cap allows only openings. Both homogeneous
    # charts together exhaust the physical law, so the microscopic test is literal.
    groups = [Group("parent", (0,), ((),), (1,)), Group("reward", (0,), ((0,), (1,))),
              Group("probe", (0,), ((),))]
    ring = DispersedRing(1, groups, ((0, 0), (1, 0), (0, 0), (2, 0)), 2, 2, F(1, 128))
    raw = 0
    for b in BITS:
        empty, gas = ring.make_chart(b)
        expanded = sum(prod((gas.activity(c) for c in components(gas.ports, s)), start=F(1))
                       for s in subsets(gas.host))
        physical = direct(ring, (b,), set(), set()) // 3**len(ring.letters)
        assert empty*expanded*((W**ring.spacer-1)//3)**len(ring.letters) == physical
        raw += physical
    assert ring.count_interval(F(1, 9)) == (raw, raw)
    def pinned(pins):
        allowed = tuple(w for w in groups[1].words if 0 not in pins or w[0] == pins[0])
        local = [groups[0], Group("reward", (0,), allowed), groups[2]]
        return DispersedRing(1, local, ring.letters, ring.demand_after, ring.spacer, ring.penalty, 0)
    for bit in BITS:
        expected = F(pinned({0: bit}).exact_count(), raw)
        assert conditional_probability_interval(pinned, {}, {0: bit}, F(1, 40)) == (expected, expected)
        assert conditional_probability_interval(pinned, {0: bit}, {0: bit}, F(1, 40)) == (1, 1)
        assert conditional_probability_interval(pinned, {0: bit}, {0: 1-bit}, F(1, 40)) == (0, 0)
    draw = ring.prepare_sampler()
    seen = set()
    for _ in range(40):
        tau, words, colors = draw(rng)
        assert len(colors) == len(ring.letters)*(1+ring.spacer) and set(colors) <= set(COLORS)
        assert words[0] == words[2] == () and words[1] in ((0,), (1,))
        seen.add((tau, words[1]))
    assert len(seen) == 4
    return len(seen)


if __name__ == "__main__":
    marks, colors, pinned, physical = physical_controls()
    print(f"{marks} dispersed XOR coefficients, {colors} marked colors, {pinned} pin masses, "
          f"{physical} full shifted-spacer expansions.")
    print(f"{host_controls()} individual host neighborhoods, 31 exact square edge counts.")
    gases = small_gases()
    ratios, roots, charts = ratio_controls(gases)
    print(f"{ratios} truncated ratios, {roots} rooted proposal probabilities, {charts} exact two-chart races.")
    print(f"{factory_controls()} harmonic and boundary identities, two scripted factory boundary exits.")
    print(f"24 induced gas draws, 24 exact chart draws, all {sampling_controls(gases)} selector/reward "
          "patterns in 40 complete microscopic draws.")
