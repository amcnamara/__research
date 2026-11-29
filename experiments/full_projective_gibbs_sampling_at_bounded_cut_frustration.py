"""Keep the true Walsh cells at the ends of a bounded number of uncut graph edges."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cached_property
from itertools import combinations

from estimating_full_projective_means_from_the_weak_pair_table import WeakPairTable, energy_census
from full_projective_laws_from_recovered_bipartite_cut_graphs import BipartiteNativeGenerator, odds_denominator
from marked_temperature_response_of_native_parity_rows import parity_polynomials
from passive_packet_perfect_sample import coin, weighted_index
from recovering_the_cut_graph_from_unpinned_projective_signs import edge_orientation


@dataclass(frozen=True)
class CutChart:
    uncut: tuple
    majority: tuple
    cells: tuple


class FrustratedClusterLaw:
    def __init__(self, graph, *, budget=2):
        if type(budget) is not int or budget < 1:
            raise ValueError("a positive integer old-edge frustration budget is required")
        self.graph, self.model = graph, graph.model
        self.ratio = graph.model.ratio
        self.table = WeakPairTable(self.model)
        seen, pending = {0}, [0]
        while pending:
            fresh = set(graph.adj[pending.pop()]) - seen
            pending.extend(fresh)
            seen.update(fresh)
        if len(seen) != len(graph.groups) or not graph.edges:
            raise ValueError("the positive-frustration correction expects a connected nonempty graph")
        self.edge_count = len(graph.edges)
        self.edge_set = set(graph.edges)
        base_errors = self.model.g.syndrome(graph.base) ^ self.model.signs
        self.line_signs = base_errors.to_bytes((len(self.model.g.lines) + 7) // 8, "little")
        self.optimal = {}
        for f in range(min(budget, self.edge_count) + 1):
            for uncut in combinations(range(self.edge_count), f):
                bits = self.orientation(uncut)
                if bits is not None:
                    self.optimal[uncut] = CutChart(uncut, bits, self.endpoint_cells(uncut))
            if self.optimal:
                break
        if not self.optimal or f == 0:
            raise ValueError("no strictly positive minimum uncut count within the supplied budget")
        self.f = f
        chart = next(iter(self.optimal.values()))
        self.ground = graph.point_word(chart.majority)
        self.minimum = graph.baseline - graph.length**2 * (self.edge_count - f)
        assert self.model.loss(self.ground) == self.minimum
        self.bases = tuple(combinations(range(self.edge_count), f))
        self.slots = 1 << max(len(chart.cells) for chart in self.optimal.values())
        vertices = len(graph.groups)
        gamma_den = 1 << min(vertices, 2 * f + 2)
        outside_den = 4 << min(vertices, 2 * f)
        self.divisor = max(6 * (1 + f * gamma_den), 4 + 3 * outside_den)
        self.moves = len(self.model.weak) + self.edge_count - self.f
        cap = max(32, self.moves)
        self.copy_den = odds_denominator(self.ratio, graph.length, cap, divisor=self.divisor)
        self.edge_den = odds_denominator(self.ratio, graph.length**2, cap, divisor=self.divisor)

    def orientation(self, uncut):
        missed = set(uncut)
        signs = edge_orientation(len(self.graph.groups),
                                 [(a, b, 1 if e in missed else -1) for e, (a, b) in enumerate(self.graph.edges)])
        return None if signs is None else tuple(int(x < 0) for x in signs)

    def pair_bit(self, a, b):
        index = self.model.g.line_index(a, b)
        return (self.line_signs[index // 8] >> (index % 8)) & 1

    def endpoint_cells(self, uncut):
        active = sorted({v for e in uncut for v in self.graph.edges[e]})
        cells = []
        for i in active:
            others = [self.graph.groups[j][0] for j in active
                      if j != i and tuple(sorted((i, j))) not in self.edge_set]
            blocks = defaultdict(int)
            for a in self.graph.groups[i]:
                pattern = sum(self.pair_bit(a, b) << h for h, b in enumerate(others))
                blocks[pattern] |= 1 << (a - 1)
            if len(blocks) > 1:
                cells.extend(blocks.values())
        return tuple(cells)

    def chart(self, base, extras):
        if extras and extras[0] <= base[-1]:
            return None
        if not extras:
            return self.optimal.get(base)
        uncut = base + extras
        bits = self.orientation(uncut)
        return None if bits is None else CutChart(uncut, bits, ())

    def candidate(self, chart, root, slot, defects):
        if slot >= 1 << len(chart.cells):
            return None
        majority = tuple(b ^ root for b in chart.majority)
        relative = self.graph.point_word(majority) ^ self.graph.base
        for i, mask in enumerate(chart.cells):
            if slot >> i & 1:
                relative |= mask
            else:
                relative &= ~mask
        relative ^= defects
        for wanted, mask in zip(majority, self.graph.group_masks):
            if (2 * (relative & mask).bit_count() > self.graph.length) != wanted:
                return None
        for i, mask in enumerate(chart.cells):
            if (2 * (relative & mask).bit_count() > mask.bit_count()) != ((slot >> i) & 1):
                return None
        return self.graph.base ^ relative

    def loss(self, word):
        edits = word ^ self.model.center
        local = sum(((edits >> (a - 1)) & 1) << i for i, a in enumerate(self.model.weak))
        return self.table.loss(local)

    def accept(self, base, extras, root, slot, defects, rng):
        chart = self.chart(base, extras)
        if chart is None:
            return None
        word = self.candidate(chart, root, slot, defects)
        if word is None:
            return None
        j, e = defects.bit_count(), len(extras)
        loss = self.loss(word) - self.minimum
        assert self.divisor * loss >= self.graph.length * j + self.graph.length**2 * e
        acceptance = self.ratio**loss * self.copy_den**j * self.edge_den**e
        return word ^ self.model.center if coin(acceptance, rng) else None

    def trial(self, rng):
        base = self.bases[rng.randrange(len(self.bases))]
        extras = tuple(e for e in range(self.edge_count) if e not in base and rng.randrange(self.edge_den + 1) == 0)
        root = rng.randrange(2)
        slot = rng.randrange(self.slots)
        defects = sum((rng.randrange(1 + self.copy_den) == 0) << (a - 1) for a in self.model.weak)
        return self.accept(base, extras, root, slot, defects, rng)

    @cached_property
    def zero_states(self):
        ground, hot = [], []
        for chart in self.optimal.values():
            for root in (0, 1):
                for slot in range(1 << len(chart.cells)):
                    word = self.candidate(chart, root, slot, 0)
                    if word is not None:
                        loss = self.loss(word) - self.minimum
                        mask = word ^ self.model.center
                        if loss:
                            hot.append((mask, loss))
                        else:
                            ground.append(mask)
        return ground, hot

    @cached_property
    def edit_masses(self):
        denominators = [self.edge_den] * (self.edge_count - self.f) + [self.copy_den] * len(self.model.weak)
        first = [Q(0)] * len(denominators)
        suffix = Q(1)
        for i in reversed(range(len(denominators))):
            first[i] = suffix / denominators[i]
            suffix += first[i]
        ground, hot = self.zero_states
        gap = min((e for _, e in hot), default=1)
        positive = 2 * len(self.bases) * self.slots * (suffix - 1)
        return denominators, first, gap, (len(ground), len(hot) * self.ratio**gap, positive)

    @property
    def ground_count(self):
        return len(self.zero_states[0])

    def sample(self, rng):
        ground, hot = self.zero_states
        denominators, first_masses, gap, classes = self.edit_masses
        while True:
            category = weighted_index(classes, rng)
            if category == 0:
                return ground[rng.randrange(len(ground))]
            if category == 1:
                word, price = hot[rng.randrange(len(hot))]
                if coin(self.ratio ** (price - gap), rng):
                    return word
                continue
            base = self.bases[rng.randrange(len(self.bases))]
            available = [e for e in range(self.edge_count) if e not in base]
            first = weighted_index(first_masses, rng)
            edits = [first] + [i for i in range(first + 1, self.moves) if rng.randrange(denominators[i] + 1) == 0]
            extras = tuple(available[i] for i in edits if i < len(available))
            defects = sum(1 << (self.model.weak[i - len(available)] - 1) for i in edits if i >= len(available))
            mask = self.accept(base, extras, rng.randrange(2), rng.randrange(self.slots), defects, rng)
            if mask is not None:
                return mask

    def minimum_mask(self):
        return self.ground ^ self.model.center

    def support_census(self, cutoff):
        counts = Counter()
        for base in self.bases:
            remaining = range(base[-1] + 1, self.edge_count)
            for e in range(min(cutoff, len(remaining)) + 1):
                for extras in combinations(remaining, e):
                    chart = self.chart(base, extras)
                    if chart is None:
                        continue
                    for j in range(min(cutoff - e, len(self.model.weak)) + 1):
                        for sites in combinations(self.model.weak, j):
                            defects = sum(1 << (a - 1) for a in sites)
                            for root in (0, 1):
                                for slot in range(1 << len(chart.cells)):
                                    word = self.candidate(chart, root, slot, defects)
                                    if word is not None:
                                        counts[self.loss(word) - self.minimum] += 1
        return counts

    def relative_sum(self, epsilon):
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must lie in (0,1]")
        v = Q(1, min(self.copy_den, self.edge_den))
        if self.moves**2 * v > 1:
            census, _, best = energy_census(self.model, self.model.weak, self.model.center)
            assert best == self.minimum
            counts = {e - best: n for e, n in census.items()}
        else:
            step = self.moves * v
            bound = 2 * len(self.bases) * self.slots * step / (1 - step)
            cutoff = 0
            while bound > epsilon / 3 and cutoff < self.moves:
                cutoff += 1
                bound *= step
            counts = self.support_census(cutoff)
        hot = sum(n for e, n in counts.items() if e)
        if hot * self.ratio <= epsilon * counts[0] / 3:
            return Q(counts[0])
        return sum(n * self.ratio**e for e, n in counts.items())


class FrustratedNativeGenerator(BipartiteNativeGenerator):
    weak_solver = staticmethod(FrustratedClusterLaw)


def native_ground_factors(law, decorated, *, joined):
    """Count literal minimizing configurations as a product of integer factors."""
    data = parity_polynomials(decorated)
    good, bad = int(data.good.nth(0)), int(data.bad.nth(1))
    if joined:
        # A specified even triple has four additive fillings, and an odd one has twelve at loss seven.
        good, bad = 4 * good**35, 12 * good**28 * bad**7
    lines = len(law.model.g.lines)
    return ((2 * law.model.g.order * law.ground_count, 1), (good, lines - law.minimum), (bad, law.minimum))
