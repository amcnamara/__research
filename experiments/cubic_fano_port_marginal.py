"""Eliminate the dispersed exterior edges and perfectly sample the remaining Fano ports."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import lcm, prod
from random import SystemRandom

from omitted_cycle_rank import weighted_index
from thermal_fano_released_ports import BITS, ReleasedPortFactors


class BinaryHeatBaths:
    """Exact random-scan maps for a supplied collection of finite binary conditionals."""

    def install_baths(self, conditionals):
        self.ports = tuple(conditionals)
        self.updates = {}
        self.influences = {}
        for v, (ns, probabilities) in conditionals.items():
            denominator = lcm(*(p.denominator for p in probabilities.values()))
            self.updates[v] = (ns, denominator, {x: int(denominator*p) for x, p in probabilities.items()})
            self.influences[v] = {
                w: max(abs(p-probabilities[x[:i]+(1-x[i],)+x[i+1:]]) for x, p in probabilities.items())
                for i, w in enumerate(ns)}
        self.alpha = max((sum(row.values()) for row in self.influences.values()), default=F(0))

    def bounding_update(self, state, v, ticket):
        ns, _, thresholds = self.updates[v]
        options = [BITS if state[w] is None else (state[w],) for w in ns]
        values = {int(ticket < thresholds[x]) for x in product(*options)}
        state[v] = values.pop() if len(values) == 1 else None

    def perfect_ports(self, rng, pins=None):
        pins = {} if pins is None else dict(pins)
        if not pins.keys() <= self.updates.keys() or any(b not in BITS for b in pins.values()):
            raise ValueError("port pins must assign Boolean values to recognized ports")
        free = tuple(v for v in self.ports if v not in pins)
        if not free:
            return pins
        history = []
        while True:
            earlier = []
            for _ in range(max(1, len(history))):
                v = rng.choice(free)
                earlier.append((v, rng.randrange(self.updates[v][1])))
            history = earlier + history
            state = dict.fromkeys(self.ports) | pins
            for v, ticket in history:
                self.bounding_update(state, v, ticket)
            if None not in state.values():
                return state


class CubicPortLaw(ReleasedPortFactors, BinaryHeatBaths):
    def __init__(self, rows, fixed_body, exterior_pins, t):
        super().__init__(rows, fixed_body, exterior_pins, t)
        self.ports = tuple(star.port for star in self.stars)
        self.fields = {star.port: list(star.body_weights) for star in self.stars}
        self.neighbors = {v: {} for v in self.ports}
        self.bonds = {}
        ends = defaultdict(list)
        for filling in self.ordinary:
            if filling.contacts:
                raise ValueError("a dispersed shared edge must join two released-port packets")
            self.constant *= filling.sums[()]
        for star in self.stars:
            for contacts, zero, one in zip(star.contacts, *star.fillings):
                if len(contacts) > 1:
                    raise ValueError("a dispersed packet has at most one free shared exterior")
                if contacts:
                    ends[contacts[0]].append((star.port, (zero, one)))
                else:
                    for b, filling in enumerate((zero, one)):
                        self.fields[star.port][b] *= filling.sums[()]
        for x, pair in ends.items():
            if len(pair) != 2:
                raise ValueError("a dispersed edge must have two ends")
            (v, left), (w, right) = pair
            if v == w or w in self.neighbors[v]:
                raise ValueError("the dispersed sharing graph must be simple")
            mat = tuple(tuple(sum(a.sums[(b,)]*c.sums[(b,)] for b in BITS)
                              for c in right) for a in left)
            self.neighbors[v][w] = mat
            self.neighbors[w][v] = tuple(zip(*mat))
            self.bonds[x] = (v, w, left, right)

        conditionals = {}
        for v in self.ports:
            ns = tuple(self.neighbors[v])
            probabilities = {}
            for bits in product(BITS, repeat=len(ns)):
                weights = [self.fields[v][b]*prod(self.neighbors[v][w][b][value]
                                                  for w, value in zip(ns, bits)) for b in BITS]
                probabilities[bits] = weights[1]/sum(weights)
            conditionals[v] = ns, probabilities
        self.install_baths(conditionals)

    def weight(self, ports):
        """Native mass of a complete port word with every legal exterior summed."""
        value = self.constant * prod(self.fields[v][ports[v]] for v in self.ports)
        for v, w, _, _ in self.bonds.values():
            value *= self.neighbors[v][w][ports[v]][ports[w]]
        return value

    def restore(self, ports, rng):
        word = self.fixed | self.pins | ports
        for x, (v, w, left, right) in self.bonds.items():
            weights = [left[ports[v]].sums[(b,)]*right[ports[w]].sums[(b,)] for b in BITS]
            word[x] = weighted_index(weights, rng)

        def fill(packet):
            key = tuple(word[u] for u in packet.contacts)
            bits, weights = zip(*packet.options[key])
            word.update(zip(packet.packet.outside, bits[weighted_index(weights, rng)]))

        for star in self.stars:
            for packet in star.fillings[ports[star.port]]:
                fill(packet)
        for packet in self.ordinary:
            fill(packet)
        return word

    def sample(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.restore(self.perfect_ports(rng), rng)
