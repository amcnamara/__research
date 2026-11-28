"""Contract a genuine three-lead native junction and sample its dispersed port neighbors."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil, prod
from random import SystemRandom

from cubic_fano_port_marginal import BinaryHeatBaths
from perfect_fano_winding import exact_choice
from thermal_fano_exterior_sampling import ceil_log2
from thermal_fano_released_ports import BITS, ReleasedPortFactors


class Junction:
    def __init__(self, star, endpoints):
        self.star = star
        self.ports = tuple(v for v, _ in endpoints)
        self.ends = tuple(pair for _, pair in endpoints)
        self.boundaries = [dict(zip(star.scope, x)) for x in product(BITS, repeat=len(star.scope))]
        self.weights, self.table = {}, {}
        for bits in product(BITS, repeat=3):
            fillings = [pair[b] for pair, b in zip(self.ends, bits)]
            weights = [star.table[tuple(x[v] for v in star.scope)]*
                       prod(f.sums[tuple(x[v] for v in f.contacts)] for f in fillings)
                       for x in self.boundaries]
            self.weights[bits] = weights
            self.table[bits] = sum(weights)

    def key(self, ports):
        return tuple(ports[v] for v in self.ports)

    def restore(self, ports, rng):
        bits = self.key(ports)
        boundary = exact_choice(self.boundaries, self.weights[bits], rng)
        word = boundary | self.star.recover(boundary, None, rng)
        for pair, b in zip(self.ends, bits):
            f = pair[b]
            word.update(f.draw(tuple(boundary[v] for v in f.contacts), None, rng))
        return word


class JunctionNetwork(ReleasedPortFactors, BinaryHeatBaths):
    """Use literal fields and packet laws, with the two shores recognized from shared sites."""

    def __init__(self, rows, fixed_body, exterior_pins, t=F(1, 64)):
        super().__init__(rows, fixed_body, exterior_pins, t)
        ends = defaultdict(list)
        for star in self.stars:
            for j, packet in enumerate(star.group):
                for x in packet.outside:
                    ends[x].append((star.port, j))
        for f in self.ordinary:
            for x in f.packet.outside:
                if x in ends:
                    raise ValueError("ordinary exterior packets must be private")
                ends[x] = []
            self.constant *= f.sums[()]
        links = {s.port: [] for s in self.stars}
        for endpoints in ends.values():
            if len(endpoints) > 2:
                raise ValueError("a shared exterior must have two endpoints")
            if len(endpoints) == 2:
                (v, i), (w, j) = endpoints
                links[v].append((i, w, j))
                links[w].append((j, v, i))
        by_port = {s.port: s for s in self.stars}
        dispersed = set()
        for v, neighbors in links.items():
            if len(neighbors) != 3 or len({w for _, w, _ in neighbors}) != 3:
                raise ValueError("a native star must have three distinct neighbors")
            sizes = sorted(sum(i == j for i, _, _ in neighbors) for j in range(3))
            if sizes == [1, 1, 1]:
                dispersed.add(v)
            elif sizes != [0, 1, 2]:
                raise ValueError("a junction must use two exteriors of one packet and one of another")
        self.fields = {v: by_port[v].body_weights for v in sorted(dispersed)}
        self.junctions = []
        incident = {v: [] for v in self.fields}
        for v in sorted(by_port):
            if any((w in dispersed) == (v in dispersed) for _, w, _ in links[v]):
                raise ValueError("every junction must meet three dispersed stars")
            if v in dispersed:
                continue
            endpoints = [(w, tuple(layer[j] for layer in by_port[w].fillings))
                         for _, w, j in sorted(links[v])]
            junction = Junction(by_port[v], endpoints)
            self.junctions.append(junction)
            for w in junction.ports:
                incident[w].append(junction)
        conditionals = {}
        for v, factors in incident.items():
            ns = tuple(sorted({w for f in factors for w in f.ports if w != v}))
            probabilities = {}
            for bits in product(BITS, repeat=len(ns)):
                x = dict(zip(ns, bits))
                weights = []
                for b in BITS:
                    x[v] = b
                    weights.append(self.fields[v][b]*prod(f.table[f.key(x)] for f in factors))
                probabilities[bits] = weights[1]/sum(weights)
            conditionals[v] = ns, probabilities
        self.install_baths(conditionals)

    def weight(self, ports):
        """Absolute unnormalized native mass after summing everything except dispersed ports."""
        return self.constant*prod(self.fields[v][ports[v]] for v in self.ports)*prod(
            f.table[f.key(ports)] for f in self.junctions)

    def sample(self, rng=None, port_pins=None):
        if self.alpha >= 1:
            from deleting_three_port_fano_junctions import JunctionDeletion
            return JunctionDeletion(self, port_pins).sample(rng)
        rng = SystemRandom() if rng is None else rng
        ports = self.perfect_ports(rng, port_pins)
        return self.restore(ports, rng)

    def restore(self, ports, rng):
        word = self.fixed | self.pins | ports
        for f in self.junctions:
            word.update(f.restore(ports, rng))
        for f in self.ordinary:
            word.update(f.draw((), None, rng))
        return word

    def relative_partition(self, epsilon, failure, rng=None):
        eps, delta = F(epsilon), F(failure)
        if not 0 < eps <= 1 or not 0 < delta < 1:
            raise ValueError("supply a relative error in (0,1] and failure probability in (0,1)")
        n = len(self.ports)
        if n <= 10:
            return sum(self.weight(dict(zip(self.ports, bits))) for bits in product(BITS, repeat=n))
        if self.alpha >= 1:
            return self.deterministic_partition(eps)
        rng = SystemRandom() if rng is None else rng
        error = eps/(16*n)
        samples = ceil((ceil_log2(2*n/delta)+1)/(2*error**2))
        prefix, probability = {}, F(1)
        for v in self.ports:
            ones = sum(self.perfect_ports(rng, prefix)[v] for _ in range(samples))
            prefix[v] = int(2*ones >= samples)
            probability *= F(max(ones, samples-ones), samples)
        return self.weight(prefix)/probability

    def deterministic_partition(self, epsilon, port_pins=None):
        from deleting_three_port_fano_junctions import JunctionDeletion
        return JunctionDeletion(self, port_pins).partition(epsilon)
