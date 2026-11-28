"""Joint native thermal draws of released physical Fano ports and their signed exteriors."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import SystemRandom

from mixed_fano_port_completion import packet_profile
from perfect_fano_winding import exact_boundary, exact_choice
from shared_fano_nae_exteriors import fails, recognize
from thermal_fano_exterior_sampling import HalfEdgeSampler, ceil_log2, dyadic_choice


BITS = (0, 1)


def native_choice(options, weights, width, rng):
    if width is None:
        return exact_choice(options, weights, rng)
    return dyadic_choice(options, weights, width, rng)


def packet_weights(packet, body, t):
    costs, flip = packet_profile(packet, body)
    return {bits: t**costs[sum(b ^ flip ^ packet.default[v] for b, v in zip(bits, packet.outside))]
            for bits in product(BITS, repeat=4)}


def ternary_products(table):
    """One product per complementary pair, taking the representative whose first bit is zero."""
    return [table[x]*table[tuple(1-b for b in x)] for x in product(BITS, repeat=3) if not x[0]]


class PacketFilling:
    def __init__(self, packet, body, pins, contacts, t):
        self.packet, self.contacts = packet, contacts
        self.options = defaultdict(list)
        for bits, w in packet_weights(packet, body, t).items():
            full = dict(zip(packet.outside, bits))
            if all(v not in pins or pins[v] == x for v, x in full.items()):
                key = tuple(full[v] for v in contacts)
                self.options[key].append((bits, w))
        self.sums = {key: sum(w for _, w in records) for key, records in self.options.items()}

    def draw(self, key, width, rng):
        values, weights = zip(*self.options[key])
        return dict(zip(self.packet.outside, native_choice(values, weights, width, rng)))


class TableLaw(HalfEdgeSampler):
    def __init__(self, tables, pins, t, native_rows):
        self.tables, self.pins, self.t, self.rows = tables, dict(pins), t, native_rows
        all_sites = {v for scope, _ in tables for v in scope}
        if not self.pins.keys() <= all_sites:
            raise ValueError('a reduced pin must occur on the boundary graph')
        self.sites = tuple(sorted(all_sites-self.pins.keys()))
        following = {v: 2*j for j, v in enumerate(self.sites)}
        self.factors = []
        for scope, table in tables:
            free = [i for i, v in enumerate(scope) if v not in self.pins]
            entries = {tuple(x[i] for i in free): w for x, w in table.items()
                       if all(v not in self.pins or self.pins[v] == x[i] for i, v in enumerate(scope))}
            positions = tuple(following[scope[i]] for i in free)
            self.factors.append((positions, entries))
            for i in free:
                following[scope[i]] += 1
        if any(following[v] not in (2*j+1, 2*j+2) for j, v in enumerate(self.sites)):
            raise ValueError('more than two incidences of a boundary site')
        self.pair_mask = sum(1 << (2*j) for j in range(len(self.sites)))

    def weight(self, mask):
        return prod(table[tuple((mask >> i) & 1 for i in ends)] for ends, table in self.factors)

    def acceptance(self, current, candidate):
        return min(F(1), self.weight(candidate)/self.weight(current))

    def energy_bound(self):
        return self.rows

    def repin(self, pins):
        return TableLaw(self.tables, pins, self.t, self.rows)


class PortStar:
    """Sum the one physical port once across its three packets and its original body tests."""

    def __init__(self, port, group, body_rows, fixed, pins, incidence, t):
        self.port = port
        self.group = group
        local_sites = [v for packet in group for v in packet.outside]
        if len(group) != 3 or len(set(local_sites)) != 12:
            raise ValueError('expected three incident packets with disjoint exterior quartets')
        self.scope = tuple(sorted(v for v in local_sites if incidence[v] == 2 and v not in pins))
        self.contacts = tuple(tuple(v for v in p.outside if v in self.scope) for p in group)
        self.body_weights, self.fillings = [], []
        for b in BITS:
            body = fixed | {port: b}
            self.body_weights.append(t**sum(fails(row, body) for row in body_rows))
            self.fillings.append([PacketFilling(packet, body, pins, contacts, t)
                                  for packet, contacts in zip(group, self.contacts)])
        self.table = {}
        for bits in product(BITS, repeat=len(self.scope)):
            boundary = dict(zip(self.scope, bits))
            self.table[bits] = sum(self.port_weights(self.keys(boundary)))
        self.max_loss = 18+len(body_rows)

    def keys(self, word):
        return [tuple(word[v] for v in contacts) for contacts in self.contacts]

    def port_weights(self, keys):
        return [self.body_weights[b]*prod(f.sums[key] for f, key in zip(self.fillings[b], keys)) for b in BITS]

    def certified(self):
        if sum(bool(contacts) for contacts in self.contacts) <= 1 or len(self.scope) <= 2:
            return True
        if len(self.scope) == 3:
            values = ternary_products(self.table)
            return 2*max(values) <= sum(values)
        return False

    def recover(self, boundary, width, rng):
        keys = self.keys(boundary)
        b = native_choice(BITS, self.port_weights(keys), width, rng)
        result = {self.port: b}
        for filling, key in zip(self.fillings[b], keys):
            result.update(filling.draw(key, width, rng))
        return result


class ReleasedPortFactors:
    """The native incidences, body costs and exterior fillings before eliminating ports."""

    def __init__(self, rows, fixed_body, exterior_pins, t):
        self.t = F(t)
        if not 0 < self.t < 1:
            raise ValueError('penalty must lie strictly between zero and one')
        packets, body_rows = recognize(rows)
        incidence = Counter(v for packet in packets for v in packet.outside)
        outside = set(incidence)
        body_sites = {abs(v) for row in rows for v in row}-outside
        if not fixed_body.keys() <= body_sites or not exterior_pins.keys() <= outside:
            raise ValueError('supply body and exterior values on their respective sites')
        if any(b not in BITS for b in (*fixed_body.values(), *exterior_pins.values())):
            raise ValueError('pin values must be Boolean')
        free = body_sites-fixed_body.keys()
        self.fixed = fixed_body
        self.pins = dict(exterior_pins)
        self.stars, self.ordinary = [], []
        incident, body_by_port = defaultdict(list), defaultdict(list)
        for packet in packets:
            active = free.intersection(packet.ports)
            if len(active) > 1:
                raise ValueError('the implemented joint model requires at most one free port per packet')
            if active:
                incident[next(iter(active))].append(packet)
            else:
                contacts = tuple(v for v in packet.outside if incidence[v] == 2 and v not in exterior_pins)
                filling = PacketFilling(packet, fixed_body, exterior_pins, contacts, self.t)
                self.ordinary.append(filling)
        constant = 0
        for row in body_rows:
            active = free.intersection(map(abs, row))
            if len(active) > 1:
                raise ValueError('a body row meets two released stars')
            if active:
                body_by_port[next(iter(active))].append(row)
            else:
                constant += fails(row, fixed_body)
        self.constant = self.t**constant
        for v in sorted(free):
            star = PortStar(v, incident[v], body_by_port[v], fixed_body, exterior_pins, incidence, self.t)
            self.stars.append(star)


class ReleasedPortLaw(ReleasedPortFactors):
    def __init__(self, rows, fixed_body, exterior_pins, t):
        super().__init__(rows, fixed_body, exterior_pins, t)
        if any(not star.certified() for star in self.stars):
            raise ValueError('the released star lies outside the certified winding classes')
        tables = [(f.contacts, f.sums) for f in self.ordinary]
        tables.append(((), {(): self.constant}))
        tables.extend((star.scope, star.table) for star in self.stars)
        self.boundary = TableLaw(tables, {}, self.t, len(rows))

    def sample(self, epsilon, rng=None):
        eps = F(epsilon)
        if not 0 < eps <= 1:
            raise ValueError('epsilon must lie in (0,1]')
        rng = SystemRandom() if rng is None else rng
        choices = 4*len(self.stars)+len(self.ordinary)
        max_loss = max([6]+[s.max_loss for s in self.stars])
        width = 13+max_loss*ceil_log2(1/self.t)+ceil_log2(32*(1+choices)/eps)
        return self.complete(self.boundary.sample(eps/4, rng), width, rng)

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.complete(exact_boundary(self.boundary, rng), None, rng)

    def complete(self, boundary, width, rng):
        word = self.fixed | self.pins | boundary
        for star in self.stars:
            word.update(star.recover(word, width, rng))
        for filling in self.ordinary:
            key = tuple(word[v] for v in filling.contacts)
            word.update(filling.draw(key, width, rng))
        return word

    def relative_partition(self, epsilon, failure, rng=None):
        return self.boundary.relative_partition(epsilon, failure, rng)
