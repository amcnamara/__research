"""Exact nested Gibbs correction through cluster copies, forest orientations and strong ports."""

from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations
from random import SystemRandom

from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource, inner_tables
from estimating_full_projective_means_from_the_weak_pair_table import energy_census
from marked_temperature_response_of_native_parity_rows import COLD, parity_polynomials
from passive_packet_perfect_sample import coin
from projective_line_native_profiles import recognize_quartets
from recovering_signed_five_row_paths import recover_printed_junctions
from recovering_the_cut_graph_from_unpinned_projective_signs import RecoveredCutGraph, edge_orientation
from sampling_signed_projective_line_quartets import complete_minimum_source_word
from winding_at_signed_five_row_junctions import complete_source_word, floor_log2


def odds_denominator(ratio, price_numerator, cap, *, divisor=4):
    exponent = floor_log2(1 / ratio) * price_numerator // divisor
    if exponent < cap:
        exponent = floor_log2(1 / ratio**price_numerator) // divisor
    return 1 << min(cap, exponent)


class BipartiteClusterLaw:
    def __init__(self, graph):
        self.graph, self.model = graph, graph.model
        self.ratio = self.model.ratio
        if any(not neighbors for neighbors in graph.adj):
            raise ValueError("the copy correction requires no isolated old graph vertex")
        colors = edge_orientation(len(graph.groups), [(a, b, -1) for a, b in graph.edges])
        if colors is None:
            raise ValueError("the recovered cut graph must be bipartite")
        self.reference = tuple(int(v < 0) for v in colors)
        self.ground = graph.point_word(self.reference)
        self.minimum = self.model.loss(self.ground)
        self.component = [-1] * len(colors)
        self.paths = [0] * len(colors)
        self.forest_size = self.components = 0
        for root in range(len(colors)):
            if self.component[root] >= 0:
                continue
            self.component[root] = self.components
            self.components += 1
            queue = deque([root])
            while queue:
                a = queue.popleft()
                for b in graph.adj[a]:
                    if self.component[b] < 0:
                        self.component[b] = self.component[a]
                        self.paths[b] = self.paths[a] | (1 << self.forest_size)
                        self.forest_size += 1
                        queue.append(b)
        self.component_for_site = {a: self.component[i] for i, group in enumerate(graph.groups) for a in group}
        self.moves = len(self.model.weak) + self.forest_size
        cap = max(32, self.moves)
        self.copy_den = odds_denominator(self.ratio, graph.length, cap)
        self.wall_den = odds_denominator(self.ratio, graph.length**2, cap)

    def candidate(self, phases, walls, defects):
        word = self.graph.base ^ defects
        length = self.graph.length
        for i, mask in enumerate(self.graph.group_masks):
            bit = self.reference[i] ^ ((phases >> self.component[i]) & 1) ^ ((self.paths[i] & walls).bit_count() % 2)
            edited = (defects & mask).bit_count()
            # A tie belongs to the plus majority in the recovered cluster frame.
            if 2 * edited > length or (2 * edited == length and bit):
                return None
            if bit:
                word ^= mask
        return word

    def trial(self, rng):
        phases = rng.randrange(1 << self.components)
        walls = sum((rng.randrange(1 + self.wall_den) == 0) << i for i in range(self.forest_size))
        defects = sum((rng.randrange(1 + self.copy_den) == 0) << (a - 1) for a in self.model.weak)
        word = self.candidate(phases, walls, defects)
        if word is None:
            return None
        if walls or defects:
            j, w = defects.bit_count(), walls.bit_count()
            price = self.model.loss(word) - self.minimum
            assert 4 * price >= self.graph.length * j + self.graph.length**2 * w
            acceptance = self.ratio**price * self.copy_den**j * self.wall_den**w
            if not coin(acceptance, rng):
                return None
        return word ^ self.model.center

    def sample(self, rng):
        while True:
            weak = self.trial(rng)
            if weak is not None:
                return weak

    def minimum_mask(self):
        return self.ground ^ self.model.center

    def support_counts(self, edits):
        """Sum true multiplicities over the phases on components actually reading copy errors."""
        walls = defects = 0
        touched = set()
        for i in edits:
            if i < self.forest_size:
                walls |= 1 << i
            else:
                a = self.model.weak[i - self.forest_size]
                defects |= 1 << (a - 1)
                touched.add(self.component_for_site[a])
        parts = sorted(touched)
        multiplicity = 1 << (self.components - len(parts))
        counts = Counter()
        for assignment in range(1 << len(parts)):
            phases = sum(((assignment >> i) & 1) << h for i, h in enumerate(parts))
            word = self.candidate(phases, walls, defects)
            if word is not None:
                counts[self.model.loss(word) - self.minimum] += multiplicity
        return counts

    def relative_sum(self, epsilon):
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must belong to (0,1]")
        roots = 1 << self.components
        outside = ((1 + Q(1, self.copy_den)) ** len(self.model.weak)
                   * (1 + Q(1, self.wall_den)) ** self.forest_size - 1)
        if outside <= epsilon:
            return Q(roots)
        v = Q(1, min(self.copy_den, self.wall_den))
        if self.moves**2 * v > 1:
            census, _, best = energy_census(self.model, self.model.weak, self.model.center)
            assert best == self.minimum
            return sum(n * self.ratio**(e - best) for e, n in census.items())
        step = self.moves * v
        next_tail = step / (1 - step)
        counts = Counter({0: roots})
        for size in range(1, self.moves + 1):
            if next_tail <= epsilon:
                break
            for edits in combinations(range(self.moves), size):
                counts.update(self.support_counts(edits))
            next_tail *= step
        return sum(n * self.ratio**e for e, n in counts.items())


class BipartiteNativeGenerator:
    weak_solver = staticmethod(BipartiteClusterLaw)

    def __init__(self, geometry, signs, ratio, weight, fill, minimize, **law_options):
        self.geometry, self.weight, self.ratio = geometry, weight, ratio
        self.fill, self.minimize = fill, minimize
        self.graph = RecoveredCutGraph(geometry, signs, ratio if ratio < 1 else Q(1, 2))
        self.weak = self.weak_solver(self.graph, **law_options)

    @classmethod
    def joined(cls, source, t=COLD, **law_options):
        t = Q(t)
        _, slices, transfer = inner_tables(source.decorated, t)
        def fill(port, rng):
            values = source._sources(port, rng, slices)
            return source._output(complete_source_word(source.rows, source.decorated, t, values, rng))
        return cls(source.geometry, source.signs, transfer.ratio, transfer.fixed_anchor[0],
                   fill, source.complete_at_ports, **law_options)

    @classmethod
    def single(cls, rows, decorated=False, t=COLD, coordinates=None, **law_options):
        t = Q(t)
        if not 0 < t <= 1:
            raise ValueError("physical activity must lie in (0,1]")
        rows = tuple(tuple(row) for row in rows)
        geometry, names, signs = recognize_quartets(rows)
        good, bad, _, _ = parity_polynomials(decorated).evaluate(t)
        def bits(port):
            return {v: (port >> (i - 1)) & 1 for i, v in enumerate(names) if i}
        def output(word):
            if coordinates is None:
                return word
            return {abs(v): word[a] ^ (v < 0) for a, v in coordinates.items()}
        def fill(port, rng):
            return output(complete_source_word(rows, decorated, t, bits(port), rng))
        def minimize(port):
            return output(complete_minimum_source_word(rows, decorated, bits(port)))
        return cls(geometry, signs, bad / good, good, fill, minimize, **law_options)

    @classmethod
    def from_printed(cls, printed, t=COLD, *, joined=True, **law_options):
        if joined:
            return cls.joined(ProjectivePortSource.from_printed(printed), t, **law_options)
        rows, decorated, coordinates = recover_printed_junctions(printed)
        return cls.single(rows, decorated, t, coordinates, **law_options)

    def minimum_word(self):
        return self.minimize(self.weak.ground)

    def sample_exact(self, rng=None):
        if rng is None:
            rng = SystemRandom()
        if self.ratio == 1:
            port = rng.getrandbits(self.geometry.points)
        else:
            port = self.graph.model.sample_with(self.weak.sample, rng)
        return self.fill(port, rng)

    def partition_factors(self, epsilon):
        if not 0 < Q(epsilon) <= 1:
            raise ValueError("relative tolerance must belong to (0,1]")
        if self.ratio == 1:
            return ((2 << self.geometry.points, 1), (self.weight, len(self.geometry.lines)))
        mass = self.graph.model.relative_orbit_sum(epsilon, self.weak)
        return ((2 * self.geometry.order * mass, 1), (self.ratio, self.weak.minimum),
                (self.weight, len(self.geometry.lines)))

    def relative_partition(self, epsilon):
        total = Q(1)
        for weight, power in self.partition_factors(epsilon):
            total *= weight**power
        return total
