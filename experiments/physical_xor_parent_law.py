"""Score and draw the physical inputs of a one-layer graph of output-first gates."""

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import SystemRandom

from interior_selector_marginal import A, W, private
from known_parent_xor_gas import (BITS, COLORS, ROWS, DispersedRing, Group, WeightedGas, chart_factors,
                                 chart_selector, endpoint_sum, path_ring)
from passive_packet_perfect_sample import coin, weighted_index


def open_factor(control, left, following, demand):
    return F(int((left-following-demand) % 3 == 0)) if control else F(1, 3)


class ParentStage:
    """Parent stage for a printed layout, with arbitrary parent pins and free outputs."""

    def __init__(self, base, reads, parent_count, pins=None):
        self.base = base
        self.count = parent_count
        self.pins = {} if pins is None else dict(pins)
        if any(i not in range(parent_count) or h not in BITS for i, h in self.pins.items()):
            raise ValueError("invalid parent pin")
        self.reads = tuple(map(tuple, reads))
        if len(self.reads) != len(base.groups):
            raise ValueError("parent scopes must match the printed groups")
        self.free = frozenset(range(parent_count)) - self.pins.keys()
        self.theta = F(3, W**(base.spacer+1)-1)
        self.scale = F(W**(base.spacer+1)-1, 3*W)**len(base.letters)
        zones = [set() for _ in range(parent_count)]
        by_vertex = [set() for _ in base.ports]
        pin_letters = [0]*parent_count
        for g, (group, scope) in enumerate(zip(base.groups, self.reads)):
            if len(scope) != {"copy": 2, "parent": 1}.get(group.kind, 0):
                raise ValueError("a work group has the wrong number of parents")
            if any(i not in range(parent_count) for i in scope):
                raise ValueError("a work group reads an unknown parent")
            if group.kind == "copy" and set(group.words) != set(product(BITS, repeat=5)):
                raise ValueError("the parent stage requires unobserved outputs and private gates")
            if group.kind == "parent":
                pin_letters[scope[0]] += len(base.positions[g])
            for i in self.free.intersection(scope):
                zones[i].update(base.zones[g])
                for v in base.zones[g]:
                    by_vertex[v].add(i)
        letter_odds = F(endpoint_sum(0, False, None, None), endpoint_sum(1, False, None, None))
        if any(letter_odds**r != base.penalty for r in set(pin_letters)):
            raise ValueError("the isolated parent odds must match the number of printed pin letters")
        self.parent_zones = tuple(map(frozenset, zones))
        self.by_vertex = tuple(map(frozenset, by_vertex))
        self._denominator = lru_cache(maxsize=8*len(reads))(self._reference_mass)

    def port(self, v):
        return self.base.ports[v].union(*(self.parent_zones[i] for i in self.by_vertex[v]))

    def parent_group(self, g, h):
        group = self.base.groups[g]
        return replace(group, parents=tuple(h[i] for i in self.reads[g])) if self.reads[g] else group

    def word_table(self, g, group, tau, colors, opened):
        weights = []
        length = len(self.base.letters)
        for word in group.words:
            controls = group.controls(tau, word)
            weight = 1
            for j, slot in self.base.positions[g]:
                c = controls[slot]
                weight *= endpoint_sum(c, group.kind == "probe", colors.get(j), None)
                if j in opened:
                    weight *= open_factor(c, colors[j], colors[(j+1) % length], int(j == self.base.demand_after))
            weights.append(weight)
        return weights

    def _reference_mass(self, g, b, parent_bits):
        group = self.base.groups[g]
        if self.reads[g]:
            group = replace(group, parents=parent_bits)
        return sum(self.word_table(g, group, (b,)*self.base.n, {}, ()))

    def reference(self, b):
        h = {**dict.fromkeys(self.free, 0), **self.pins}
        return prod(self._denominator(g, b, tuple(h[i] for i in scope)) for g, scope in enumerate(self.reads)) * (
            (2 if b else 1+self.base.penalty)**len(self.free))

    def local(self, b, component):
        tau, opened = self.base.objects(b, component)
        groups = tuple(g for g, zone in enumerate(self.base.zones) if not zone.isdisjoint(component))
        parents = sorted(set().union(*(self.by_vertex[v] for v in component)))
        lefts = sorted(set(opened).union((j+1) % len(self.base.letters) for j in opened))
        return tau, frozenset(opened), groups, parents, lefts

    def local_ratio(self, b, tau, groups, h, colors, opened):
        value = F(1)
        for g in groups:
            group = self.parent_group(g, h)
            scalar = sum(self.word_table(g, group, tau, colors, opened))
            value *= F(scalar, self._denominator(g, b, tuple(h[i] for i in self.reads[g])))
        return value

    def probability_one(self, b):
        return F(1, 2) if b else self.base.penalty / (1+self.base.penalty)

    def reference_probability(self, b, parents, word):
        p = self.probability_one(b)
        return p**sum(word) * (1-p)**(len(word)-sum(word))

    def draw_reference(self, b, parents, rng):
        return {i: int(coin(self.probability_one(b), rng)) for i in parents}

    def activity(self, b, component):
        if 2*sum(v < self.base.n for v in component) > self.base.n:
            return F(0)
        tau, opened, groups, parents, lefts = self.local(b, component)
        total = F(0)
        for word in product(BITS, repeat=len(parents)):
            h = {**self.pins, **dict(zip(parents, word))}
            parent_mass = self.reference_probability(b, parents, word)
            total += parent_mass * sum(self.local_ratio(b, tau, groups, h, dict(zip(lefts, cs)), opened)
                                       for cs in product(COLORS, repeat=len(lefts)))
        return self.theta**len(opened) * total

    def trial(self, b, component, rng):
        """Return touched parent bits on acceptance; None means retry."""
        defects = sum(v < self.base.n for v in component)
        if 2*defects > self.base.n:
            return None
        tau, opened, groups, parents, lefts = self.local(b, component)
        drawn = self.draw_reference(b, parents, rng)
        h = {**self.pins, **drawn}
        if not self.accept_physical_marks(b, tau, opened, groups, lefts, h, self.base.penalty**defects, rng):
            return None
        return drawn

    def accept_physical_marks(self, b, tau, opened, groups, lefts, h, selector_envelope, rng):
        """Thin the isolated group ratios and spacer marks at supplied parent values."""
        scalar = self.local_ratio(b, tau, groups, h, {}, ())
        if not coin(scalar / selector_envelope, rng):
            return False
        colors, controls = {}, {}
        needed = set(lefts)
        for g in groups:
            group = self.parent_group(g, h)
            index = weighted_index(self.word_table(g, group, tau, {}, ()), rng)
            bits = group.controls(tau, group.words[index])
            for j, slot in self.base.positions[g]:
                if j in needed:
                    controls[j] = bits[slot]
                    colors[j] = weighted_index([endpoint_sum(bits[slot], group.kind == "probe", x, None)
                                                for x in COLORS], rng)
        for j in opened:
            f = open_factor(controls[j], colors[j], colors[(j+1) % len(self.base.letters)],
                            int(j == self.base.demand_after))
            if not coin(f, rng):
                return False
        return True

    def gas(self, b):
        # The one-selector finite control forbids every selector defect by the cap.
        raw_rate = min(self.base.penalty, F(1, 2**96)) if self.base.n == 1 else self.base.penalty
        rates = [raw_rate]*self.base.n + [self.theta]*len(self.base.letters)
        return WeightedGas([self.port(v) for v in range(len(rates))], rates,
                           lambda c: self.activity(b, c), lambda c, rng: self.trial(b, c, rng) is not None)

    def exact_count(self):
        total = 0
        order = sorted(self.free)
        for values in product(BITS, repeat=len(order)):
            h = {**self.pins, **dict(zip(order, values))}
            total += self.fixed_parents(tuple(h[i] for i in range(self.count))).exact_count()
        return total

    def fixed_parents(self, h):
        """The original physical ring ready for exact completion at this parent word."""
        if len(h) != self.count or any(x not in BITS for x in h) or any(h[i] != x for i, x in self.pins.items()):
            raise ValueError("the supplied parent word conflicts with the requested pins")
        groups = [self.parent_group(g, h) for g in range(len(self.reads))]
        return DispersedRing(self.base.n, groups, self.base.letters, self.base.demand_after,
                             self.base.spacer, self.base.penalty, self.base.demand_step)

    def atom_weight(self, parents, completion):
        """Original integer mass of a fully specified parent, work, selector and color word."""
        ring = self.base
        tau, work, colors = completion
        if (len(parents) != self.count or any(x not in BITS for x in parents)
                or any(parents[v] != x for v, x in self.pins.items())
                or len(tau) != ring.n or any(x not in BITS for x in tau)
                or len(work) != len(ring.groups) or len(colors) != (ring.spacer+1)*len(ring.letters)
                or any(x not in range(3) for x in colors)):
            return 0
        controls = []
        for g, w in enumerate(work):
            group = self.parent_group(g, parents)
            if tuple(w) not in group.words:
                return 0
            controls.append(group.controls(tau, w))
        weight = 1
        for j, (g, slot) in enumerate(ring.letters):
            start = j*(ring.spacer+1)
            left, right = colors[start:start+2]
            weight *= private(controls[g][slot], ring.groups[g].kind == "probe")[left][right]
            for step in range(ring.spacer):
                following = colors[(start+step+2) % len(colors)]
                demand = int(j == ring.demand_after and step == ring.demand_step)
                weight *= A + int((right-following-demand) % 3 == 0)
                right = following
        return weight

    def atom_probability(self, parents, completion, epsilon):
        weight = self.atom_weight(parents, completion)
        if not weight:
            return F(0), F(0)
        lower, upper = self.count_interval(epsilon)
        return F(weight, upper), min(F(1), F(weight, lower))

    def count_interval(self, epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must be in (0,1]")
        if epsilon < F(4, 1 << self.base.n):
            total = self.exact_count()
            return total, total
        lower = upper = 0
        for b in BITS:
            gas = self.gas(b)
            lo = hi = self.reference(b)
            for _, _, g_lo, g_hi in chart_factors(gas, epsilon / (8*len(gas.host))):
                lo *= g_lo
                hi *= g_hi
            lower += lo
            upper += hi
        return self.scale*lower*(1-F(1, 1 << self.base.n)), self.scale*upper

    def draw_chart(self, b, gas, rng):
        components = gas.sample(gas.host, rng)
        support = frozenset().union(*components)
        tau, _ = self.base.objects(b, support)
        if b != int(2*sum(tau) > self.base.n):
            return None
        h = dict(self.pins)
        for c in components:
            bits = self.trial(b, c, rng)
            while bits is None:
                bits = self.trial(b, c, rng)
            h.update(bits)
        h.update(self.draw_reference(b, self.free - h.keys(), rng))
        return tuple(h[i] for i in range(self.count))

    def prepare_sampler(self):
        gases = tuple(self.gas(b) for b in BITS)
        choose = chart_selector(gases, tuple(self.reference(b) for b in BITS))

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                b = choose(rng)
                h = self.draw_chart(b, gases[b], rng)
                if h is not None:
                    return h
        return draw

    def prepare_full_sampler(self):
        parent_draw = self.prepare_sampler()

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            parents = parent_draw(rng)
            return parents, self.fixed_parents(parents).prepare_sampler()(rng)
        return draw


def parent_path(k, sites, repeat, coupling, spacer, order=None, pins=None, probe_site=0,
                demand_after=None, demand_step=None):
    """Build the physical parent stage using path_ring's selector and private-letter order."""
    ring = path_ring((0,)*(k+1), sites, repeat, coupling, spacer, order=order, demand_after=demand_after,
                     probe_site=probe_site, demand_step=demand_step)
    parent_site = {v: i for i, v in enumerate(sites[:k+1])}
    reads, copies = [], 0
    for group in ring.groups:
        if group.kind == "parent":
            reads.append((parent_site[group.sites[0]],))
        elif group.kind == "copy":
            edge = copies//24
            reads.append((edge, edge+1))
            copies += 1
        else:
            reads.append(())
    return ParentStage(ring, reads, k+1, pins)


@dataclass(frozen=True)
class DecodedGateBody:
    parent_ids: tuple
    selector_ids: tuple
    work_ids: tuple
    stage: ParentStage

    def named_draw(self, parents, completion):
        tau, work, colors = completion
        bits = dict(zip(self.parent_ids, parents))
        bits.update(zip(self.selector_ids, tau))
        for identifiers, word in zip(self.work_ids, work):
            bits.update(zip(identifiers, word))
        return bits, colors

    def prepare_sampler(self):
        """Return an exact draw of all named Boolean variables and the cyclic colors."""
        full_draw = self.stage.prepare_full_sampler()

        def draw(rng=None):
            return self.named_draw(*full_draw(rng))
        return draw


def decode_gate_body(clauses, spacer, demand_after, pins=None, demand_step=None):
    """Read a promised one-layer graph of complete output-first binary gates.

    The cyclic row at each private edge is a tuple of signed printed identifiers.
    The selector graph, physical strengths and spacer data come from the original
    compiler. Parent pins use the printed identifiers. Parallel outputs count
    separately towards the 66-output incidence bound at each parent.
    """
    clauses = tuple(tuple(row) for row in clauses)
    if any(not row or len(row) > 3 or len({abs(x) for x in row}) != len(row) or 0 in row for row in clauses):
        raise ValueError("expected private Boolean controls from the printed XOR body")
    binary = Counter(tuple(sorted(row)) for row in clauses if len(row) == 2)
    if any(row[0] >= 0 or row[1] <= 0 for row in binary):
        raise ValueError("a printed binary row must be an implication")
    equalities = {row for row in binary if (-row[1], -row[0]) in binary}
    selectors = sorted({abs(v) for row in equalities for v in row})
    index = {v: j for j, v in enumerate(selectors)}
    pin = {-neg: pos for neg, pos in binary.keys()-equalities}
    repeats = {binary[-x, t] for x, t in pin.items()}
    if (len(pin) != len(binary.keys()-equalities) or len(repeats) != 1 or
            any(t not in index or x in index for x, t in pin.items())):
        raise ValueError("inconsistent variable or reward pin roles")
    repeat, = repeats
    guards, tails, values = {}, {}, {}
    for row in {row for row in clauses if len(row) == 3}:
        ids = {abs(x) for x in row}
        aux, = ids - index.keys() - pin.keys()
        sites = ids & index.keys()
        if sites:
            t, = sites
            o, = ids & pin.keys()
            if guards.setdefault(aux, (t, o)) != (t, o):
                raise ValueError("inconsistent guard scope")
            if -t in row:
                value = int(-o in row) ^ int(aux in row)
                if values.setdefault(aux, value) != value:
                    raise ValueError("conflicting output values at one parent setting")
        else:
            scope = tuple(sorted(ids-{aux}))
            if -aux not in row or len(scope) != 2:
                raise ValueError("invalid private gate tail")
            setting = tuple(int(-x in row) for x in scope)
            if tails.setdefault(aux, (scope, setting)) != (scope, setting):
                raise ValueError("inconsistent gate tail")
    if guards.keys() != tails.keys() or guards.keys() != values.keys():
        raise ValueError("every gate needs its four guard rows and its parent tail")
    parent_ids = sorted({v for scope, _ in tails.values() for v in scope})
    pid = {v: i for i, v in enumerate(parent_ids)}
    copies = defaultdict(dict)
    for aux, (t, o) in guards.items():
        scope, setting = tails[aux]
        if setting in copies[o]:
            raise ValueError("duplicated forbidden parent row")
        copies[o][setting] = (scope, t, aux)
    edges = Counter()
    groups, reads, letters, work_ids = [], [], [], []

    def add(group, scope=(), names=()):
        groups.append(group)
        reads.append(scope)
        work_ids.append(names)
        return len(groups)-1

    output = {}
    for o, gates in sorted(copies.items()):
        if gates.keys() != set(ROWS) or len({info[0] for info in gates.values()}) != 1:
            raise ValueError("incomplete four-setting output packet")
        ports = (index[pin[o]], *(index[gates[r][1]] for r in ROWS))
        scope = gates[ROWS[0]][0]
        edges[scope] += 1
        auxiliaries = tuple(gates[r][2] for r in ROWS)
        table = tuple(values[aux] for aux in auxiliaries)
        output[o] = add(Group("copy", ports, tuple(product(BITS, repeat=5)), (0, 0), table),
                        tuple(pid[x] for x in scope), (o, *auxiliaries))
    if not edges or set(pid) & output.keys() or not set(pid) <= pin.keys():
        raise ValueError("the printed body must have separate inputs and outputs")
    work_sites = [pin[x] for x in (*pid, *output)] + [t for t, _ in guards.values()]
    if len(set(work_sites)) != len(work_sites):
        raise ValueError("every source variable and original clause needs its own selector slot")
    degrees = Counter()
    neighbors = defaultdict(set)
    for (u, v), count in edges.items():
        degrees[u] += count
        degrees[v] += count
        neighbors[u].add(v)
        neighbors[v].add(u)
    if max(degrees.values()) > 66:
        raise ValueError("a parent feeds more than 66 output packets")
    seen, todo = set(), [parent_ids[0]]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(neighbors[u]-seen)
    if seen != set(parent_ids):
        raise ValueError("the parent graph must be connected")
    reward = {x: add(Group("reward", (index[t],), ((0,), (1,))), names=(x,)) for x, t in pin.items()
              if x not in output and x not in pid}
    if Counter(pin[x] for x in reward) != Counter(selectors):
        raise ValueError("each selector needs one private reward")
    probes = 0
    printed_slots = Counter()
    for row in clauses:
        if len(row) == 1:
            g = add(Group("probe", (index[row[0]],), ((),)))
            probes += 1
            slot = 0
        elif len(row) == 2:
            neg, pos = sorted(row)
            x = -neg
            slot = 0
            if (neg, pos) in equalities:
                g = add(Group("equality", (index[x], index[pos]), ((),)))
            elif x in pid:
                g = add(Group("parent", (index[pos],), ((),), (0,)), (pid[x],))
            else:
                g = output[x] if x in output else reward[x]
        else:
            aux, = (abs(x) for x in row if abs(x) in guards)
            t, o = guards[aux]
            _, setting = tails[aux]
            g = output[o]
            head = 1+5*ROWS.index(setting)
            if any(abs(x) == t for x in row):
                tv, ov, av = (int(-x in row) for x in (t, o, aux))
                guard = int(ov != values[aux])
                if av != 1-(tv & guard):
                    raise ValueError("guard truth table differs from the decoded output predicate")
                slot = head+2*tv+guard
            else:
                slot = head+4
            printed_slots[g, slot] += 1
        letters.append((g, slot))
    if any(printed_slots[g, slot] != repeat for g in output.values() for slot in range(1, 21)):
        raise ValueError("the five clauses of every private gate must have the printed multiplicity")
    if probes != 1:
        raise ValueError("the physical ring must have a single neutral probe")
    ring = DispersedRing(len(selectors), groups, letters, demand_after, spacer,
                         F(2559, 2560)**repeat, demand_step)
    given = {} if pins is None else {pid[x]: b for x, b in pins.items()}
    return DecodedGateBody(tuple(parent_ids), tuple(selectors), tuple(work_ids),
                           ParentStage(ring, reads, len(parent_ids), given))


def from_private_clauses(clauses, spacer, demand_after, pins=None, demand_step=None):
    """Recover the sorted parent identifiers and stage of the unsigned 24-copy XOR path."""
    body = decode_gate_body(clauses, spacer, demand_after, pins, demand_step)
    copies = Counter()
    for group, scope in zip(body.stage.base.groups, body.stage.reads):
        if group.kind == "copy":
            if group.table != (0, 1, 1, 0):
                raise ValueError("expected unsigned XOR")
            copies[scope] += 1
    degree = Counter(v for edge in copies for v in edge)
    if (any(count != 24 for count in copies.values()) or max(degree.values()) > 2 or
            sum(d == 1 for d in degree.values()) != 2):
        raise ValueError("expected 24 distinct copies along each edge of a connected path")
    return body.parent_ids, body.stage
