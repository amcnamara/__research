"""Exact filtering of an honest native path when only paired core counts are observed."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil

from paired_core_counts_in_the_split_walk import PairedCoreTopology
from passive_packet_perfect_sample import weighted_index


class LaneCountFilter:
    """One independent local posterior per site. A tick reveals its owner, registration and count change."""

    def __init__(self, model, k, initial, *, expose_auxiliary=True):
        self.topology = PairedCoreTopology(model, k)
        self.expose_auxiliary = expose_auxiliary
        words = self.topology.unpack(initial)
        self.weights = [{word: 1} for word in words]
        self.visible = [list(self.topology.counts(i, word)) for i, word in enumerate(words)]
        self.registered = 0

    def _label(self, site, bit, word):
        width = self.topology.width[site]
        if bit < 2*width:
            slot = bit % width
        elif self.expose_auxiliary:
            slot = bit-width
        else:
            return (1, -1, -1, 0)
        return 1, site, slot, 1-2*((word >> bit) & 1)

    def outcomes(self, owner):
        """Integer owner posterior numerators for each possible public return."""
        graph = self.topology
        result = defaultdict(Counter)
        for word, mass in self.weights[owner].items():
            idle = 0
            for row, (support, corner) in graph.local[owner]:
                if word & support != corner:
                    idle += 3
                    continue
                for literal in row:
                    bit = abs(literal)-1
                    result[self._label(owner, bit, word)][word ^ (1 << bit)] += mass
                if len(row) == 2:
                    result[1, -1, -1, 0][word] += mass
            for tail, dest, slot in graph.outgoing[owner]:
                if not ((word >> tail) & 1) or self.visible[dest][slot]:
                    idle += 3
                    continue
                result[self._label(owner, tail, word)][word ^ (1 << tail)] += mass
                result[1, dest, slot, 1][word] += 2*mass
            if idle:
                result[0, -1, -1, 0][word] += idle*mass
        return result

    def _install(self, owner, label, weights):
        registered, site, slot, change = label
        self.weights[owner] = weights
        if site >= 0 and site != owner:
            width = self.topology.width[site]
            if change != 1 or self.visible[site][slot] != 0:
                raise ArithmeticError("a remote update must add one at an empty inlet pair")
            after = Counter()
            for word, mass in self.weights[site].items():
                for bit in (slot, slot+width):
                    after[word | (1 << bit)] += mass
            self.weights[site] = after
        if site >= 0 and slot < self.topology.width[site]:
            self.visible[site][slot] += change
        self.registered += registered

    def observe(self, owner, label):
        outcomes = self.outcomes(owner)
        if label not in outcomes:
            raise ValueError("zero-probability observation")
        denominator = 3 * len(self.topology.owned[owner]) * sum(self.weights[owner].values())
        probability = Fraction(sum(outcomes[label].values()), denominator)
        self._install(owner, label, outcomes[label])
        return probability

    def draw_tick(self, rng):
        k = self.topology.k
        ticket = rng.randrange(64*k)
        owner = ticket//48 if ticket < 48*k else k + (ticket-48*k)//16
        outcomes = self.outcomes(owner)
        labels = tuple(outcomes)
        chosen = labels[weighted_index([sum(outcomes[label].values()) for label in labels], rng)]
        self._install(owner, chosen, outcomes[chosen])
        return owner, chosen

    def draw_clones(self, rng):
        word = [0] * (48*self.topology.k)
        for site, posterior in enumerate(self.weights):
            options = tuple(posterior)
            local = options[weighted_index([posterior[x] for x in options], rng)]
            for j, v in enumerate(self.topology.names[site]):
                word[v-1] = (local >> j) & 1
        return word

    def loss_counts(self, cap=None):
        histogram, total = {0: 1}, 1
        for i, posterior in enumerate(self.weights):
            local = Counter()
            for word, mass in posterior.items():
                local[self.topology.local_loss(i, word, self.visible)] += mass
            total *= sum(local.values())
            combined = Counter()
            for f, weight in histogram.items():
                for g, mass in local.items():
                    if cap is None or f+g <= cap:
                        combined[f+g] += weight*mass
            histogram = combined
        return histogram, total

    def pass_probability(self, threshold):
        hist, total = self.loss_counts(ceil(threshold)-1)
        return Fraction(sum(hist.values()), total)
