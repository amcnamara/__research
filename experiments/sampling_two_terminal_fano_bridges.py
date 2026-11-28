"""Sample literal mixed Fano layouts whose winding components have two external leads."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil, prod
from random import SystemRandom

from counting_cubic_fano_port_words import PortDeletion
from perfect_fano_winding import exact_boundary, exact_choice
from shared_fano_nae_exteriors import fails
from thermal_fano_released_ports import BITS, ReleasedPortFactors, ReleasedPortLaw, TableLaw


PAIRS = tuple(product(BITS, repeat=2))


def coin(probability, rng):
    return rng.randrange(probability.denominator) < probability.numerator


def small_cross(table):
    ratio = table[0, 0]*table[1, 1]/(table[0, 1]*table[1, 0])
    return min(ratio, 1/ratio)


class BinaryPorts:
    """The positive port law, with each signed bridge already in physical coordinates."""

    def __init__(self, fields, tables, t):
        self.t, self.fields, self.tables = t, fields, tables
        self.ports = tuple(sorted(fields))
        self.neighbors = {v: {} for v in self.ports}
        for (v, w), table in tables.items():
            mat = tuple(tuple(table[i, j] for j in BITS) for i in BITS)
            self.neighbors[v][w] = mat
            self.neighbors[w][v] = tuple(zip(*mat))

    def weight(self, word):
        unary = prod(self.fields[v][word[v]] for v in self.ports)
        return unary*prod(table[word[v], word[w]] for (v, w), table in self.tables.items())

    @staticmethod
    def restore(word, rng):
        return word

    def exact_proposal(self):
        if all(small_cross(table) >= F(3, 25) for table in self.tables.values()):
            return PortDeletion(self, measured_bonds=True).sample
        words = [dict(zip(self.ports, bits)) for bits in product(BITS, repeat=len(self.ports))]
        weights = [self.weight(w) for w in words]
        return lambda rng: exact_choice(words, weights, rng)


class WindingBridge:
    def __init__(self, stars, endpoints, t):
        self.stars, self.endpoints = stars, endpoints
        common = [(s.scope, s.table) for s in stars]
        self.models = {}
        for b in PAIRS:
            leaves = [fillings[i] for fillings, i in zip(endpoints, b)]
            self.models[b] = TableLaw(common+[(f.contacts, f.sums) for f in leaves],
                                      {}, t, 26*len(stars)+12)
        self.sites = self.models[0, 0].sites

    def ratios(self, word):
        single = []
        for zero, one in self.endpoints:
            key = tuple(word[v] for v in zero.contacts)
            single.append(one.sums[key]/zero.sums[key])
        a, b = single
        return {(0, 0): F(1), (1, 0): a, (0, 1): b, (1, 1): a*b}

    def evidence(self):
        return {b: sum(law.weight(law.coherent_mask(i)) for i in range(1 << len(self.sites)))
                for b, law in self.models.items()}

    def draw(self, b, rng):
        return exact_boundary(self.models[b], rng)

    def restore(self, b, rng):
        word = self.draw(b, rng)
        for star in self.stars:
            word.update(star.recover(word, None, rng))
        for i, pair in zip(b, self.endpoints):
            filling = pair[i]
            word.update(filling.draw(tuple(word[v] for v in filling.contacts), None, rng))
        return word


class BridgeMap:
    """One common heat bath given shared reference averages and four possible last samples."""

    def __init__(self, fields, t, common, last, m):
        self.baseline = BinaryPorts(fields, common, t)
        self.propose = self.baseline.exact_proposal()
        self.ratios = {}
        lower = upper = F(1)
        for e, table in common.items():
            by_old = {a: {b: (m-1+last[e][a][b]/table[b])/m for b in PAIRS} for a in PAIRS}
            values = [z for row in by_old.values() for z in row.values()]
            lower *= min(values)
            upper *= max(values)
            self.ratios[e] = by_old
        self.upper = upper
        self.flag = min(F(1, 4), lower/upper)

    def probability(self, old, word):
        return prod(by_old[old[v], old[w]][word[v], word[w]]
                    for (v, w), by_old in self.ratios.items())/self.upper

    def replay(self, old, rng):
        # Conditional on an unflagged first uniform, only its unused interval is random.
        word = self.propose(rng)
        p = (self.probability(old, word)-self.flag)/(1-self.flag)
        if coin(p, rng):
            return word
        while True:
            word = self.propose(rng)
            if coin(self.probability(old, word), rng):
                return word


class BridgeNetwork(ReleasedPortFactors):
    def __init__(self, rows, fixed_body, exterior_pins, t, dispersed_ports):
        super().__init__(rows, fixed_body, exterior_pins, t)
        by_port = {s.port: s for s in self.stars}
        dispersed = set(dispersed_ports)
        if not dispersed or not dispersed <= by_port.keys():
            raise ValueError("supply the dispersed released ports")
        owners = defaultdict(list)
        for p, star in by_port.items():
            for j, packet in enumerate(star.group):
                for x in packet.outside:
                    owners[x].append((p, j))
        ordinary_sites = set()
        for filling in self.ordinary:
            for x in filling.packet.outside:
                if x in ordinary_sites or x in owners:
                    raise ValueError("ordinary packets must be private")
                ordinary_sites.add(x)
            self.constant *= filling.sums[()]
        links = {p: {} for p in by_port}
        for x, ends in owners.items():
            if len(ends) == 1:
                continue
            if len(ends) != 2:
                raise ValueError("each shared exterior must have exactly two ends")
            (v, i), (w, j) = ends
            if v == w or w in links[v] or v in dispersed and w in dispersed:
                raise ValueError("the separated sharing graph must be simple")
            links[v][w], links[w][v] = i, j
        self.fields = {p: by_port[p].body_weights for p in dispersed}
        for p, neighbors in links.items():
            counts = sorted(list(neighbors.values()).count(j) for j in range(3))
            if counts != ([1, 1, 1] if p in dispersed else [0, 1, 2]):
                raise ValueError("the supplied body has a different contact geometry")
        self.bridges = {}
        remaining = set(by_port)-dispersed
        while remaining:
            start = remaining.pop()
            stack, component, leads = [start], [start], []
            while stack:
                p = stack.pop()
                for v in links[p]:
                    if v in remaining:
                        remaining.remove(v)
                        stack.append(v)
                        component.append(v)
                    elif v in dispersed:
                        leads.append((v, links[v][p]))
            leads.sort()
            edge = tuple(v for v, _ in leads)
            if len(edge) != 2 or edge[0] == edge[1] or edge in self.bridges:
                raise ValueError("each winding component must replace one distinct cubic edge")
            endpoints = [tuple(layer[j] for layer in by_port[v].fillings) for v, j in leads]
            self.bridges[edge] = WindingBridge([by_port[p] for p in component], endpoints, self.t)

    def enumerated_ports(self):
        return BinaryPorts(self.fields, {e: bridge.evidence() for e, bridge in self.bridges.items()}, self.t)

    def deterministic_partition(self, epsilon):
        """Deterministic relative count when each enumerated bridge has logarithmic size."""
        return self.constant*PortDeletion(self.enumerated_ports(), measured_bonds=True).partition(epsilon)

    def restore(self, ports, rng):
        word = self.fixed | self.pins | ports
        for (v, w), bridge in self.bridges.items():
            word.update(bridge.restore((ports[v], ports[w]), rng))
        for filling in self.ordinary:
            word.update(filling.draw((), None, rng))
        return word

    def new_map(self, m, rng):
        common, last = {}, {}
        for e, bridge in self.bridges.items():
            sums = dict.fromkeys(PAIRS, F(0))
            for _ in range(m-1):
                ratios = bridge.ratios(bridge.draw((0, 0), rng))
                for b in PAIRS:
                    sums[b] += ratios[b]
            common[e] = {b: w/(m-1) for b, w in sums.items()}
            last[e] = {a: bridge.ratios(bridge.draw(a, rng)) for a in PAIRS}
        return BridgeMap(self.fields, self.t, common, last, m)

    def pool_ports(self, rng):
        n, d = len(self.fields), len(self.bridges)
        m = 1+ceil(max(8*d/self.t**8, 100000*(n+d+1)/self.t**16))
        history = []
        while True:
            update = self.new_map(m, rng)
            if coin(update.flag, rng):
                ports = update.propose(rng)
                break
            history.append(update)
        for later in reversed(history):
            ports = later.replay(ports, rng)
        return ports

    def sample(self, rng=None):
        if self.t != F(1, 64):
            raise ValueError("the unbounded-bridge pool budget is calibrated at t=1/64")
        rng = SystemRandom() if rng is None else rng
        cutoff = max(10, 2*len(self.stars).bit_length())
        if all(len(bridge.sites) <= cutoff for bridge in self.bridges.values()):
            ports = PortDeletion(self.enumerated_ports(), measured_bonds=True).sample(rng)
        else:
            ports = self.pool_ports(rng)
        return self.restore(ports, rng)

    def relative_partition(self, epsilon, failure, rng=None):
        eps, alpha = F(epsilon), F(failure)
        if not 0 < eps <= 1 or not 0 < alpha < 1:
            raise ValueError("relative accuracy and failure probability must be in range")
        if self.t != F(1, 64):
            raise ValueError("the four-table error margin is calibrated at t=1/64")
        rng = SystemRandom() if rng is None else rng
        d = len(self.bridges)
        estimates = {}
        for e, bridge in self.bridges.items():
            table = {}
            for b, law in bridge.models.items():
                estimate = law.relative_partition(eps/(100*(d+1)), alpha/(4*d), rng)
                # Each coherent assignment uses one entry from every local table.
                lo = (1 << len(law.sites))*prod(min(f.values()) for _, f in law.tables)
                hi = (1 << len(law.sites))*prod(max(f.values()) for _, f in law.tables)
                table[b] = min(hi, max(lo, estimate))
            if small_cross(table) < F(3, 25):
                return F(1)
            estimates[e] = table
        ports = BinaryPorts(self.fields, estimates, self.t)
        return self.constant*PortDeletion(ports, measured_bonds=True).partition(eps/4)


class FewNonwindingStars:
    """Exact native draw on any wiring with a small set of pins making every star windable."""

    def __init__(self, rows, fixed, pins, t):
        factors = ReleasedPortFactors(rows, fixed, pins, t)
        chosen = set()
        for star in factors.stars:
            if not star.certified() and not chosen.intersection(star.scope):
                if len(star.scope) != 3:
                    raise ValueError("a single pin must reduce every uncovered star to arity two")
                chosen.add(star.scope[0])
        self.sites = tuple(sorted(chosen))
        self.t = factors.t
        self.zero = ReleasedPortLaw(rows, fixed, pins | dict.fromkeys(chosen, 0), t)
        self.rows = [r for r in rows if chosen.intersection(map(abs, r))]
        if len(self.rows) > 6*len(chosen):
            raise ValueError("a selected shared exterior may touch at most six native rows")

    def transform(self, original, bits):
        word = original | dict(zip(self.sites, bits, strict=True))
        change = sum(fails(r, word)-fails(r, original) for r in self.rows)
        return word, self.t**(6*len(self.sites)+change)

    def sample(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            original = self.zero.sample_exact(rng)
            word, prob = self.transform(original, (rng.randrange(2) for _ in self.sites))
            if coin(prob, rng):
                return word
