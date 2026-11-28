"""Exact native cold sampling after summing the three even differences of each triangle."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import SystemRandom

import networkx as nx

from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from passive_packet_perfect_sample import coin, weighted_index
from planar_cold_clause_partition import COLD


class TriangleStateLaw:
    """The supplied native decomposition determines all coefficients and read sets."""

    def __init__(self, law, *, removed=(), allow_frustrated=False):
        self.model = BlockWindowLaw(law)
        self.size = len(law.transfers)
        self.removed = frozenset(removed)
        if any(type(i) is not int or i not in range(self.size) for i in self.removed):
            raise ValueError("use indices of whole private packets to be deleted")
        self.base = []
        self.ratios = []
        self.effective_tables = []
        scales = list(self.model.scales)
        for i, (first, second) in enumerate(self.model.tables):
            if i in self.removed:
                first = second = (1, 1, 1, 1)
                scales[i] = 1 << len(law.transfers[i].packet.helpers)
            odds = F(first[0]*first[3], first[1]*first[2])
            if not F(1, 2) <= odds <= 2 or any(b > a for a, b in zip(first, second)):
                raise ValueError("the base pair odds or the thermal difference ratios exceed the certificate")
            self.base.append(first)
            self.ratios.append(tuple(F(b, a) for a, b in zip(first, second)))
            self.effective_tables.append((first, second))
        self.scalar = self.model.scalar * prod(scales)
        self.terms = []
        self.neighborhoods = []
        self.strong = set()
        for block in self.model.blocks:
            marks = tuple(block.marks)
            if not block.cycle or len(block.edges) != 3 or len(marks) != 3:
                raise ValueError("each retained block must be a fully marked geometric triangle")
            self.scalar *= prod(block.weights[e][0] for e in block.edges)
            terms = []
            for a, b in combinations(marks, 2):
                odds = prod(F(block.weights[block.marks[i]][1], block.weights[block.marks[i]][0]) for i in (a, b))
                if odds > COLD and allow_frustrated:
                    self.strong.add(len(self.terms))
                elif not 0 < odds <= COLD:
                    raise ValueError("a nonzero triangle pattern exceeds the native thermal bound")
                terms.append((a, b, odds))
            self.terms.append(tuple(terms))
            self.neighborhoods.append({h for i in marks for h in (i, (i+1) % self.size)})
        self.incident = [tuple(sorted({self.model.owners[i-1], self.model.owners[i]}))
                         for i in range(self.size)]
        self.neighbors = [tuple(sorted(set.union(*(self.neighborhoods[j] for j in blocks)) - {i}))
                          for i, blocks in enumerate(self.incident)]
        self.intervals = [self._intervals(i) for i in range(self.size)]

    def triangle_weights(self, block, states):
        def ratio(i):
            return self.ratios[i][2*states[i]+states[(i+1) % self.size]]

        return (F(1), *(odds*ratio(i)*ratio(j) for i, j, odds in self.terms[block]))

    def base_mass(self):
        value = IDENTITY
        for matrix in self.base:
            value = matrix_product(value, matrix)
        return self.scalar*(value[0]+value[3])

    def state_mass(self, states):
        base = prod(a[2*states[i]+states[(i+1) % self.size]] for i, a in enumerate(self.base))
        return self.scalar * base * prod(sum(self.triangle_weights(j, states)) for j in range(len(self.terms)))

    def base_pair(self, i, left, right):
        return tuple(self.base[i-1][2*left+h] * self.base[i][2*h+right] for h in BITS)

    def conditional(self, i, values):
        """Exact private-bit conditional from just the named sites in its two incident triangles."""
        values = dict(values)
        masses = list(self.base_pair(i, values[(i-1) % self.size], values[(i+1) % self.size]))
        for h in BITS:
            values[i] = h
            masses[h] *= prod(sum(self.triangle_weights(j, values)) for j in self.incident[i])
        return F(masses[1], sum(masses))

    def _intervals(self, i):
        near = ((i-1) % self.size, (i+1) % self.size)
        far = self.neighbors[i]
        if self.strong.intersection(self.incident[i]):
            probabilities = []
            for before, after, left, right in product(BITS, repeat=4):
                a = self.effective_tables[i-1][before]
                b = self.effective_tables[i][after]
                weights = [a[2*left+h]*b[2*h+right] for h in BITS]
                probabilities.append(F(weights[1], sum(weights)))
            lower, upper = min(probabilities), max(probabilities)
            if (upper-lower)*len(far) >= F(3, 4):
                raise ValueError("a strong triangle touches a state whose direct read bound is too large")
            return tuple((a, b, parents) for a, b, parents in
                         ((F(0), lower, ()), (lower, upper, far), (upper, F(1), ())) if b > a)
        distortion = (1+3*COLD) ** len(self.incident[i])
        bands = []
        for left, right in product(BITS, repeat=2):
            zero, one = self.base_pair(i, left, right)
            bands.append((F(one, distortion*zero+one), F(distortion*one, zero+distortion*one)))
        ends = sorted({F(0), F(1), *(x for pair in bands for x in pair)})
        lower = min(a for a, _ in bands)
        upper = max(b for _, b in bands)
        intervals = []
        for a, b in zip(ends, ends[1:]):
            mid = (a+b)/2
            if any(low < mid < high for low, high in bands):
                parents = far
            elif lower < mid < upper:
                parents = near
            else:
                parents = ()
            intervals.append((a, b, parents))
        if sum((b-a)*len(parents) for a, b, parents in intervals) >= F(3, 4):
            raise ArithmeticError("the certified expected number of parent reads must be below 3/4")
        return tuple(intervals)

    def update_probability(self, i, interval, values):
        """One-probability given an elementary uniform interval and its revealed parent bits."""
        low, high, parents = interval
        if not parents:
            zero, one = self.base_pair(i, 0, 0)
            prob = F(one, zero+one)
        elif len(parents) == 2 and len(self.neighbors[i]) > 2:
            zero, one = self.base_pair(i, values[(i-1) % self.size], values[(i+1) % self.size])
            prob = F(one, zero+one)
        else:
            prob = self.conditional(i, values)
        return max(F(0), min(F(1), (prob-low)/(high-low)))

    def draw_states(self, rng=None, pins=None):
        rng = SystemRandom() if rng is None else rng
        pins = dict(pins or {})
        if any(i not in range(self.size) or bit not in BITS for i, bit in pins.items()):
            raise ValueError("expected valid private state indices and values")
        history = {}
        pending = list(range(self.size))
        while pending:
            time = pending.pop()
            if time in history:
                continue
            i = time % self.size
            if i in pins:
                history[time] = None, ()
                continue
            intervals = self.intervals[i]
            index = weighted_index([b-a for a, b, _ in intervals], rng)
            interval = intervals[index]
            previous = tuple(time-1-(time-1-j) % self.size for j in interval[2])
            history[time] = interval, previous
            pending.extend(previous)
        bits = {}
        for time in sorted(history):
            i = time % self.size
            interval, previous = history[time]
            if interval is None:
                bits[time] = pins[i]
            else:
                values = {t % self.size: bits[t] for t in previous}
                bits[time] = int(coin(self.update_probability(i, interval, values), rng))
        return tuple(bits[i] for i in range(self.size))

    def draw(self, rng=None, *, pins=None):
        rng = SystemRandom() if rng is None else rng
        states = self.draw_states(rng, pins)
        differences = {}
        for j, block in enumerate(self.model.blocks):
            chosen = weighted_index(self.triangle_weights(j, states), rng)
            ones = () if chosen == 0 else self.terms[j][chosen-1][:2]
            differences.update((edge, int(i in ones)) for i, edge in block.marks.items())
        word = dict(self.model.law.core.fixed)
        word.update((v, rng.randrange(2)) for v in self.model.free)
        for vertices in nx.connected_components(self.model.graph):
            root = min(vertices)
            word[root] = 0 if root == 0 else rng.randrange(2)
            for a, b in nx.bfs_edges(self.model.graph, root):
                word[b] = word[a] ^ differences[tuple(sorted((a, b)))]
        word.pop(0, None)
        for i, transfer in enumerate(self.model.law.transfers):
            packet = transfer.packet
            a, b = (word[v] for v in packet.edge)
            left, right = states[i], states[(i+1) % self.size]
            if i in self.removed:
                k = rng.randrange(len(transfer.helper_words))
            else:
                k = weighted_index([COLD**d for d in transfer.costs[a, b, left, right]], rng)
            word[packet.left] = left
            word.update(zip(packet.helpers, transfer.helper_words[k]))
        return word
