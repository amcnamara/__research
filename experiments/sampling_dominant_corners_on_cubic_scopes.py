"""Full native draws and deterministic counts from compatible, strongly preferred signed corners."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import SystemRandom

from bounded_activity_chart_choice import partition_bounds
from paired_winding_at_native_junctions import restrict
from passive_packet_perfect_sample import perfect_gas
from three_junction_winding_on_five_external_bits import ThreeJunctionSource
from winding_at_signed_five_row_junctions import COLD, complete_source_word


class DominantCornerGas(ThreeJunctionSource):
    def __init__(self, clauses, decorated=False, pins=None, t=COLD):
        super().__init__(clauses, decorated, pins, t)
        self.sites = tuple(sorted(self.names-self.pins.keys()))
        index = {v:i for i,v in enumerate(self.sites)}
        self.reference = dict(self.pins)
        self.tables = []
        self.incident = defaultdict(list)
        neighbors = [set() for _ in self.sites]
        for scope, weights in self.signatures.items():
            free, table = restrict(scope, weights, self.pins)
            peak = max(table, key=table.get)
            maximum = table[peak]
            if any(value << 450 > maximum for bits,value in table.items() if bits != peak):
                raise ValueError("a second restricted corner exceeds the dilute activity bound")
            for v,bit in zip(free,peak):
                if self.reference.setdefault(v,bit) != bit:
                    raise ValueError("preferred signed corners disagree on a shared site")
            positions = tuple(index[v] for v in free)
            for v in positions:
                self.incident[v].append(len(self.tables))
            for i,j in combinations(positions,2):
                neighbors[i].add(j)
                neighbors[j].add(i)
            self.tables.append((positions, peak, table, maximum))
        self.ports = tuple(tuple(sorted(adjacent)) for adjacent in neighbors)

    def activity(self, component):
        touched = {i for v in component for i in self.incident[v]}
        weight = F(1)
        for i in touched:
            positions, peak, table, maximum = self.tables[i]
            bits = tuple(x ^ (v in component) for v,x in zip(positions,peak))
            weight *= F(table[bits], maximum)
        return weight

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        word = dict(self.reference)
        if self.sites:
            supports = perfect_gas(self.ports, self.activity, F(1, 1 << 150), rng)
            for component in supports:
                for i in component:
                    word[self.sites[i]] ^= 1
        return complete_source_word(self.clauses, self.decorated, self.t, word, rng)

    def partition_interval(self, epsilon):
        eps = F(epsilon)
        if not 0 < eps <= 1:
            raise ValueError("relative accuracy must lie in (0,1]")
        depth = 0
        while True:
            lower, upper = partition_bounds(self.ports, self.activity, depth, fast_decay=True)
            if upper <= (1+eps)*lower:
                scale = self.full_scale()*prod(maximum for _,_,_,maximum in self.tables)
                return scale*lower, scale*upper
            depth += 1
