"""Relative physical counts and exact conditional draws on a supplied-parent XOR path."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, prod
from random import SystemRandom

from bounded_activity_chart_choice import rooted_sets
from interior_selector_marginal import W, bridge, mul, private, trace_chain
from passive_packet_perfect_sample import advance, coin, weighted_index
from physical_cycle_wall_locations import packet
from sampler_local_views import mgg_edges


BITS = (0, 1)
COLORS = (0, 1, 2)
ROWS = tuple(product(BITS, repeat=2))
GAMMA = F(7, 8)


def scaled_coin(c, input_coin, eta, rng):
    """Exact c*p coin given independent input_coin() draws and c*p <= 1-eta."""
    if c <= 1:
        return coin(c, rng) and input_coin()
    height = (64 * eta.denominator + eta.numerator - 1) // eta.numerator
    position = 1
    while True:
        while 0 < position < height:
            if coin(c / (1 + c), rng):
                if input_coin():
                    position -= 1
            else:
                position += 1
        if not position:
            return True
        gain = 1 + eta / 2
        if not all(coin(1 / gain, rng) for _ in range(height)):
            return False
        c *= gain
        eta /= 2
        height *= 2


def tree_walk(ports, root, component):
    """Lexicographic depth-first vertex trace, including every return to a parent."""
    walk = [root]
    seen = {root}
    stack = [iter(sorted(ports[root] & component))]
    path = [root]
    while stack:
        for u in stack[-1]:
            if u not in seen:
                seen.add(u)
                path.append(u)
                walk.append(u)
                stack.append(iter(sorted(ports[u] & component)))
                break
        else:
            stack.pop()
            path.pop()
            if path:
                walk.append(path[-1])
    return tuple(walk)


class WeightedGas:
    """Gas algorithms on induced hosts, retaining each full-host activity and cap."""

    def __init__(self, ports, rates, activity, thin):
        self.ports = tuple(map(frozenset, ports))
        self.rates = tuple(rates)
        self.activity = activity
        self.thin = thin
        self.host = frozenset(range(len(ports)))
        self.grid = min(self.rates)
        peak = max(sum(self.rates[u] for u in ns | {v}) for v, ns in enumerate(self.ports))
        if self.grid <= 0 or peak > F(1, 8):
            raise ValueError("weighted closed neighborhoods must have positive rates and mass at most 1/8")

    def _terms(self, graph, root, depth):
        total = F(0)
        for component, boundary in rooted_sets(self.ports, graph, root, depth):
            term = self.activity(component)
            if not term:
                continue
            remaining = graph - {root}
            for u in sorted((component | boundary) - {root}):
                child = yield remaining, u, depth - len(component)
                term /= child
                remaining = remaining - {u}
            total += term
        step = self.grid / (1 << depth)
        return 1 + step * (total // step)

    def ratio(self, graph, root, depth):
        if not depth:
            return F(1)
        stack = [self._terms(graph, root, depth)]
        answer = None
        while stack:
            try:
                g, v, d = stack[-1].send(answer)
            except StopIteration as finished:
                stack.pop()
                answer = finished.value
            else:
                if d:
                    stack.append(self._terms(g, v, d))
                    answer = None
                else:
                    answer = F(1)
        return answer

    def bounds(self, graph, v, relative_width):
        # A short residual host can be summed directly at high precision.
        depth, radius = 0, 16 * self.rates[v]
        while 2 * radius > relative_width:
            depth += 1
            radius *= GAMMA
        if len(graph) < depth and len(graph) <= 12:
            def partition(vertices):
                total = F(0)
                for mask in product(BITS, repeat=len(vertices)):
                    support = {x for x, use in zip(vertices, mask) if use}
                    weight = F(1)
                    while support:
                        frontier = {support.pop()}
                        component = set(frontier)
                        while frontier:
                            frontier = support & set().union(*(self.ports[x] for x in frontier))
                            component.update(frontier)
                            support.difference_update(frontier)
                        weight *= self.activity(frozenset(component))
                    total += weight
                return total

            exact = partition(graph) / partition(graph - {v})
            return exact, exact
        approx = self.ratio(graph, v, depth)
        return max(F(1), approx - radius), approx + radius

    def _map(self, graph, sites, rng):
        root = sites[rng.randrange(len(sites))]
        if not rng.randrange(2):
            return root, None
        if not coin(2 * self.rates[root], rng):
            return None, None
        size = 1
        while rng.randrange(2):
            size += 1
            if size > len(sites):
                return None, None
        path, walk, seen = [root], [root], {root}
        for _ in range(2 * (size - 1)):
            if rng.randrange(2):
                remaining = F(1)
                for u in sorted(self.ports[path[-1]] & graph):
                    mass = 8 * self.rates[u]
                    if coin(mass / remaining, rng):
                        break
                    remaining -= mass
                else:
                    return None, None
                if u in seen:
                    return None, None
                path.append(u)
                seen.add(u)
            else:
                if len(path) == 1:
                    return None, None
                path.pop()
            walk.append(path[-1])
        component = frozenset(seen)
        if len(path) != 1 or tuple(walk) != tree_walk(self.ports, root, component):
            return None, None
        return (None, component) if self.thin(component, rng) else (None, None)

    def sample(self, graph, rng):
        sites = tuple(sorted(graph))
        if not sites:
            return set()
        history = []
        while True:
            history = [self._map(graph, sites, rng) for _ in range(max(1, len(history)))] + history
            state = (set(graph), set(), set())
            for instruction in history:
                advance(self.ports, state, instruction)
            unseen, possible, certain = state
            if not unseen and possible == certain:
                return certain


def chart_factors(gas, width, graph=None):
    graph = gas.host if graph is None else graph
    for v in sorted(graph):
        lo, hi = gas.bounds(graph, v, width)
        yield graph, v, lo, hi
        graph = graph - {v}


def chart_selector(gases, prefactors):
    """Choose a chart exactly in proportion to prefactor times gas partition."""
    if not gases or len(gases) != len(prefactors) or any(w <= 0 for w in prefactors):
        raise ValueError("each gas must have its own positive physical prefactor")
    scale = max(1, sum(len(gas.host) for gas in gases) - min(len(gas.host) for gas in gases))
    data = [[(g, v, (1 + F(1, 8*scale)) / lo) for g, v, lo, _ in chart_factors(gas, F(1, 16*scale))]
            for gas in gases]
    weights = [e / prod(u for _, _, u in row) for e, row in zip(prefactors, data)]

    def passes_other_charts(chosen, rng):
        for i, gas in enumerate(gases):
            if i == chosen:
                continue
            for graph, v, upper in data[i]:
                def vacant():
                    return all(v not in component for component in gas.sample(graph, rng))
                if not scaled_coin(1 / upper, vacant, F(1, 9*scale), rng):
                    return False
        return True

    def choose(rng):
        while True:
            remaining = sum(weights)
            for i, weight in enumerate(weights):
                if coin(F(weight, remaining), rng):
                    break
                remaining -= weight
            if passes_other_charts(i, rng):
                return i
    return choose


@dataclass(frozen=True)
class Group:
    kind: str
    sites: tuple
    words: tuple
    parents: tuple = ()
    table: tuple = (0, 1, 1, 0)

    def controls(self, tau, word):
        t = tau[self.sites[0]]
        if self.kind == "copy":
            out, *gates = word
            controls = [int(t or not out)]
            for row, site, gate, value in zip(ROWS, self.sites[1:], gates, self.table):
                controls.extend(packet(tau[site], gate, int(out == value), self.parents != row))
            return controls
        if self.kind == "reward":
            return (int(t or not word[0]),)
        if self.kind == "parent":
            return (int(t or not self.parents[0]),)
        if self.kind == "equality":
            return (int(not t or tau[self.sites[1]]),)
        if self.kind == "probe":
            return (t,)
        raise ValueError("unknown physical group")


@cache
def endpoint_sum(control, probe, left, right):
    matrix = private(control, probe)
    return sum(matrix[x][y] for x in (COLORS if left is None else (left,))
               for y in (COLORS if right is None else (right,)))


class DispersedRing:
    """An explicit sequence of (group, local control index) private letters."""

    def __init__(self, selectors, groups, letters, demand_after, spacer, penalty, demand_step=None):
        self.n = selectors
        self.groups = tuple(groups)
        self.letters = tuple(letters)
        self.demand_after = demand_after
        self.spacer = spacer
        self.demand_step = spacer-1 if demand_step is None else demand_step
        if spacer < 1 or self.demand_step not in range(spacer) or demand_after not in range(len(letters)):
            raise ValueError("the demand must identify an edge of a printed spacer")
        self.penalty = penalty
        self.kappa = F(3, W**spacer - 1)
        self.positions = [[] for _ in groups]
        m = len(letters)
        for j, (g, slot) in enumerate(letters):
            self.positions[g].append((j, slot))
        self.zones = []
        ports = [set() for _ in range(selectors + m)]
        for g, where in zip(groups, self.positions):
            zone = set(g.sites)
            for j, _ in where:
                zone.update((selectors+j, selectors+(j-1) % m))
            self.zones.append(frozenset(zone))
            for v in zone:
                ports[v].update(zone - {v})
        self.ports = tuple(map(frozenset, ports))

    def word_weights(self, index, tau, colors):
        group = self.groups[index]
        pins = []
        for j, slot in self.positions[index]:
            previous = (j-1) % len(self.letters)
            left = (colors[previous] - int(previous == self.demand_after)) % 3 if previous in colors else None
            pins.append((slot, left, colors.get(j)))
        result = []
        for word in group.words:
            controls = group.controls(tau, word)
            result.append(prod(endpoint_sum(controls[s], group.kind == "probe", x, y) for s, x, y in pins))
        return result

    def isolated(self, tau, colors):
        return prod(sum(self.word_weights(i, tau, colors)) for i in range(len(self.groups)))

    def objects(self, b, component):
        tau = tuple(b ^ (v in component) for v in range(self.n))
        opened = sorted(v-self.n for v in component if v >= self.n)
        return tau, opened

    def draw_groups(self, indices, tau, rng):
        choices, pairs = {}, {}
        for g in indices:
            group = self.groups[g]
            word = group.words[weighted_index(self.word_weights(g, tau, {}), rng)]
            choices[g] = word
            controls = group.controls(tau, word)
            for j, slot in self.positions[g]:
                table = private(controls[slot], group.kind == "probe")
                pairs[j] = divmod(weighted_index([entry for row in table for entry in row], rng), 3)
        return choices, pairs

    def passes(self, pairs, opened):
        return all((pairs[j][1] - pairs[(j+1) % len(self.letters)][0]) % 3 == int(j == self.demand_after)
                   for j in opened)

    def make_chart(self, b):
        empty = self.isolated((b,) * self.n, {})
        # With one selector the majority cap excludes it from every component.
        selector_rate = min(self.penalty, F(1, 2**96)) if self.n == 1 else self.penalty
        rates = [selector_rate] * self.n + [self.kappa] * len(self.letters)

        def activity(component):
            if 2 * sum(v < self.n for v in component) > self.n:
                return F(0)
            tau, opened = self.objects(b, component)
            total = sum(self.isolated(tau, dict(zip(opened, colors)))
                        for colors in product(COLORS, repeat=len(opened)))
            return self.kappa**len(opened) * F(total, empty)

        def thin(component, rng):
            count = sum(v < self.n for v in component)
            if 2*count > self.n:
                return False
            tau, opened = self.objects(b, component)
            if not coin(F(self.isolated(tau, {}), empty) / self.penalty**count, rng):
                return False
            touched = [i for i, zone in enumerate(self.zones) if zone & component]
            _, pairs = self.draw_groups(touched, tau, rng)
            return self.passes(pairs, opened)

        return empty, WeightedGas(self.ports, rates, activity, thin)

    def exact_count(self):
        raw = 0
        for tau in product(BITS, repeat=self.n):
            for words in product(*(g.words for g in self.groups)):
                controls = [g.controls(tau, w) for g, w in zip(self.groups, words)]
                tables = [mul(private(controls[g][s], self.groups[g].kind == "probe"),
                              bridge(self.spacer, int(j == self.demand_after)))
                          for j, (g, s) in enumerate(self.letters)]
                raw += trace_chain(tables)
        return raw // 3**len(self.letters)

    def count_interval(self, epsilon):
        """Bounds for the actual physical mass at original compiler strengths."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        if epsilon < F(4, 1 << self.n):
            exact = self.exact_count()
            return exact, exact
        lo = hi = 0
        for b in BITS:
            empty, gas = self.make_chart(b)
            lower = upper = empty
            for _, _, a, z in chart_factors(gas, epsilon / (8*len(gas.host))):
                lower *= a
                upper *= z
            lo += lower
            hi += upper
        scale = ((W**self.spacer - 1) // 3)**len(self.letters)
        return lo * scale * (1-F(1, 1 << self.n)), hi * scale

    def prepare_sampler(self):
        """Prepare a callable draw(rng) returning selectors, group bits and ring colors."""
        prefactors, gases = zip(*(self.make_chart(b) for b in BITS))
        choose = chart_selector(gases, prefactors)

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                b = choose(rng)
                components = gases[b].sample(gases[b].host, rng)
                support = frozenset().union(*components)
                tau, _ = self.objects(b, support)
                if b == int(2*sum(tau) > self.n):
                    break
            choices, pairs = {}, {}
            for c in components:
                indices = [i for i, zone in enumerate(self.zones) if zone & c]
                _, opened = self.objects(b, c)
                while True:
                    words, local = self.draw_groups(indices, tau, rng)
                    if self.passes(local, opened):
                        choices.update(words)
                        pairs.update(local)
                        break
            words, local = self.draw_groups(set(range(len(self.groups))) - choices.keys(), tau, rng)
            choices.update(words)
            pairs.update(local)
            colors = []
            for j in range(len(self.letters)):
                left, current = pairs[j]
                colors.extend((left, current))
                target = pairs[(j+1) % len(self.letters)][0]
                for step in range(self.spacer-1):
                    remaining = self.spacer-step-1
                    first = bridge(1, int(j == self.demand_after and step == self.demand_step))
                    rest = bridge(remaining, int(j == self.demand_after and step < self.demand_step))
                    current = weighted_index([first[current][z]*rest[z][target] for z in COLORS], rng)
                    colors.append(current)
            return tau, tuple(choices[i] for i in range(len(self.groups))), tuple(colors)
        return draw


def path_ring(parents, sites, repeat, coupling, spacer, order=None, demand_after=None, output_pins=None,
              probe_site=0, demand_step=None):
    """Build the printed XOR ring. sites lists parent pins followed by 5 slots per copy.

    order permutes the individual edge occurrences in canonical group order:
    parent repetitions, copies (pin then four output-first gates), rewards,
    each forward native edge's two equality implications, then the probe.
    output_pins maps the flattened copy index 24*edge+copy to its observed bit.
    """
    k = len(parents)-1
    if k <= 0 or min(repeat, coupling, spacer) < 1:
        raise ValueError("the path length and compiler parameters must be positive")
    side = isqrt(121*k) + 1
    n = side**2
    if len(sites) != 121*k+1 or len(set(sites)) != len(sites) or any(v not in range(n) for v in sites):
        raise ValueError("the path needs distinct selector slots for all parents, output pins and gates")
    if probe_site not in range(n):
        raise ValueError("the probe must read a printed selector")
    output_pins = {} if output_pins is None else output_pins
    if any(x not in BITS for x in parents) or any(i not in range(24*k) or x not in BITS for i, x in output_pins.items()):
        raise ValueError("invalid parent or output pin")
    groups, letters = [], []

    def append(group, slots):
        letters.extend((len(groups), slot) for slot in slots)
        groups.append(group)

    for t, h in zip(sites, parents):
        for _ in range(repeat):
            append(Group("parent", (t,), ((),), (h,)), (0,))
    for i in range(24*k):
        start = k+1 + 5*i
        allowed = tuple(w for w in product(BITS, repeat=5) if i not in output_pins or w[0] == output_pins[i])
        append(Group("copy", tuple(sites[start:start+5]), allowed, tuple(parents[i//24:i//24+2])),
               (s for s in range(21) for _ in range(repeat)))
    for t in range(n):
        append(Group("reward", (t,), ((0,), (1,))), (0,) * repeat)
    for u, v in mgg_edges(side):
        for direction in ((u, v), (v, u)):
            for _ in range(coupling*repeat):
                append(Group("equality", direction, ((),)), (0,))
    append(Group("probe", (probe_site,), ((),)), (0,))
    if order is not None:
        order = tuple(order)
        if sorted(order) != list(range(len(letters))):
            raise ValueError("order must permute the individual private letters")
        letters = [letters[i] for i in order]
    demand = len(letters)-1 if demand_after is None else demand_after
    if demand not in range(len(letters)):
        raise ValueError("the shifted demand must lie on a printed spacer")
    return DispersedRing(n, groups, letters, demand, spacer, F(2559, 2560)**repeat, demand_step)


def conditional_probability_interval(make_ring, pins, extra, epsilon):
    """Relative bounds for one specified child event; make_ring takes an output-pin dict."""
    epsilon = F(epsilon)
    if not 0 < epsilon <= 1 or any(x not in BITS for x in (*pins.values(), *extra.values())):
        raise ValueError("expected binary pins and relative accuracy in (0,1]")
    if any(i in pins and pins[i] != x for i, x in extra.items()):
        return F(0), F(0)
    if extra.keys() <= pins.keys():
        return F(1), F(1)
    parent_lo, parent_hi = make_ring(pins).count_interval(epsilon / 8)
    child_lo, child_hi = make_ring({**pins, **extra}).count_interval(epsilon / 8)
    return F(child_lo, parent_hi), min(F(1), F(child_hi, parent_lo))
