"""Exact finite transport between the two winding sectors, using torus symmetries."""

from collections import deque
from fractions import Fraction
from functools import reduce
from math import gcd
from random import SystemRandom

import networkx as nx

from directed_walls_on_the_cold_torus import PeriodicStrip, integer_pick, lift_columns
from straight_walls_on_the_cold_torus import column_defects


def columns(word, width):
    return tuple((word >> (4*j)) & 15 for j in range(width))


def packed(cols):
    return sum(c << (4*j) for j, c in enumerate(cols))


class TorusOrbits:
    def __init__(self, width, sector):
        self.width = width
        self.sector = sector
        self.mask = (1 << (4*width))-1
        self.owner = [-1]*(1 << (4*width-1))
        self.roots, self.sizes, self.energy = [], [], []
        vertical_shift = tuple(((x >> 1) | ((x & 1) << 3)) ^ (sector << 3)
                               for x in range(16))
        vertical_reflect = tuple(((x & 5) | ((x & 2) << 2) | ((x & 8) >> 2)) ^ (14*sector)
                                 for x in range(16))
        for root in range(0, self.mask+1, 2):
            if self.owner[root//2] >= 0:
                continue
            label = len(self.roots)
            self.roots.append(root)
            self.energy.append(self.loss(root))
            size = 0
            queue = deque([root])
            self.owner[root//2] = label
            while queue:
                word = queue.popleft()
                size += 1
                cols = columns(word, width)
                images = ((word >> 4) | ((word & 15) << (4*width-4)),
                          packed(cols[::-1]), packed([vertical_shift[x] for x in cols]),
                          packed([vertical_reflect[x] for x in cols]))
                for image in images:
                    image ^= self.mask if image & 1 else 0
                    if self.owner[image//2] < 0:
                        self.owner[image//2] = label
                        queue.append(image)
            self.sizes.append(size)

    def loss(self, word):
        cols = columns(word, self.width)
        return sum(column_defects(a, self.sector).bit_count()+(a^b).bit_count()
                   for a, b in zip(cols, (*cols[1:], cols[0])))

    def masses(self, activity):
        top = max(self.energy)
        p, q = Fraction(activity).as_integer_ratio()
        values = [n*p**e*q**(top-e) for e, n in zip(self.energy, self.sizes)]
        divisor = reduce(gcd, values)
        return [v//divisor for v in values]


class FiniteWindingTransport:
    """An exact orbit transport or a Hall cut with its literal source capacity."""

    def __init__(self, source, target, activity, radius):
        if source.sector != 0 or target.sector != 1 or source.width != target.width:
            raise ValueError("expected the trivial and twisted orbits of one torus")
        self.source, self.target = source, target
        self.activity, self.radius = Fraction(activity), radius
        self.allowed = [2*i for i, tag in enumerate(target.owner) if target.energy[tag] <= radius]
        source_mass, target_mass = source.masses(activity), target.masses(activity)
        s_total, t_total = sum(source_mass), sum(target_mass)
        divisor = gcd(s_total, t_total)
        self.supply = [v*(t_total//divisor) for v in source_mass]
        self.demand = [v*(s_total//divisor) for v in target_mass]
        self.total = sum(self.supply)
        assert self.total == sum(self.demand)
        network = nx.DiGraph()
        sink = len(source.roots)+len(target.roots)
        left_count = len(source.roots)
        for i, value in enumerate(self.supply):
            network.add_edge(-1, i, capacity=value)
        for j, value in enumerate(self.demand):
            network.add_edge(left_count+j, sink, capacity=value)
        for i, root in enumerate(source.roots):
            neighbors = {target.owner[(root^h)//2] for h in self.allowed}
            for j in neighbors:
                network.add_edge(i, left_count+j, capacity=self.total+1)
        residual = nx.algorithms.flow.preflow_push(network, -1, sink)
        self.flow_value = residual.graph["flow_value"]
        self.plan = []
        self.cut = None
        if self.flow_value == self.total:
            received = [0]*len(target.roots)
            for i in range(left_count):
                row = {}
                for j in network[i]:
                    value = residual[i][j]["flow"]
                    if value:
                        row[j-left_count] = value
                        received[j-left_count] += value
                assert sum(row.values()) == self.supply[i]
                self.plan.append(row)
            assert received == self.demand
        else:
            reached, pending = {-1}, [-1]
            while pending:
                u = pending.pop()
                for v, edge in residual[u].items():
                    if v not in reached and edge["flow"] < edge["capacity"]:
                        reached.add(v)
                        pending.append(v)
            targets = {j for j in range(len(target.roots)) if left_count+j not in reached}
            sources = {i for i in range(left_count) if any(j-left_count in targets for j in network[i])}
            missing = sum(self.demand[j] for j in targets)-sum(self.supply[i] for i in sources)
            assert missing == self.total-self.flow_value > 0
            self.cut = targets, sources, Fraction(missing, self.total)

    def edit(self, source_cols, rng=None):
        if not self.plan:
            raise ValueError("the hard radius has a mass deficit")
        if len(source_cols) != self.source.width or any(x not in range(16) for x in source_cols):
            raise ValueError("expected a complete four-row source")
        rng = SystemRandom() if rng is None else rng
        word = packed(source_cols)
        if word & 1:
            word ^= self.source.mask
        row = self.plan[self.source.owner[word//2]]
        dest = list(row)[integer_pick(row.values(), rng)]
        choices = [word^h for h in self.allowed if self.target.owner[(word^h)//2] == dest]
        return columns(rng.choice(choices), self.source.width)

    def draw_native(self, model, rng=None):
        rng = SystemRandom() if rng is None else rng
        src = PeriodicStrip(self.source.width, self.activity, "trivial").draw(rng)
        dest = self.edit(src, rng)
        return src, dest, lift_columns(model, dest, rng)
