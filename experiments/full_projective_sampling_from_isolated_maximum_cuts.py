"""Transport an old optimal-cut law through the unguarded projective printer."""

from collections import Counter
from fractions import Fraction as Q
from functools import partial
from itertools import combinations, product
from math import comb
from types import SimpleNamespace

from estimating_full_projective_means_from_the_weak_pair_table import WeakPairTable, energy_census
from full_projective_laws_from_recovered_bipartite_cut_graphs import BipartiteNativeGenerator, odds_denominator
from passive_packet_perfect_sample import coin, weighted_index
from planar_optimal_cuts_for_projective_sampling import PlanarOptimalCuts
from reversible_encoders_on_a_public_energy_shell import unrank_subset


class EvenCliqueOptima:
    def __init__(self, order):
        if order < 2 or order % 2:
            raise ValueError("expected a complete graph of even order")
        self.order = order
        self.uncut = order * (order - 2) // 4
        self.count = comb(order, order // 2)

    def unrank(self, rank):
        selected = set(unrank_subset(self.order, self.order // 2, rank))
        return tuple(int(i in selected) for i in range(self.order))


class UniformOptimalCutSource:
    """A supplied exact uniform old optimizer and one witness. Counting is optional for sampling."""
    count = None

    def __init__(self, graph, witness, draw, *, isolated=False):
        self.witness = tuple(witness)
        self.uncut = len(graph.edges) - graph.cut_size(self.witness)
        self.sample = draw
        self.isolated = isolated

    def tied_vertices(self):
        if not self.isolated:
            raise ValueError("a sampling-only source on an even-degree graph needs the isolation promise")
        return ()


def correction_odds(graph, method=None):
    odd = all(len(neighbors) % 2 for neighbors in graph.adj)
    ratio = graph.model.ratio
    mode = method or ("subcubes" if not odd or ratio < Q(1, 4) else "matching")
    if mode == "matching" and not odd:
        raise ValueError("the matching correction needs every old degree odd")
    if mode not in ("matching", "subcubes"):
        raise ValueError("choose the subcube or the matching correction")
    length, k = graph.length, len(graph.model.weak)
    copy = odds_denominator(ratio, length, max(32, k + length), divisor=6 if mode == "matching" else 2)
    far = odds_denominator(ratio, length**2, 2 * k + 2 * length**2 + 32)
    return mode, copy, far


class IsolatedCutLaw:
    def __init__(self, graph, *, optimum=None, method=None):
        self.graph, self.model = graph, graph.model
        self.length, self.q = graph.length, len(graph.groups)
        self.k = len(self.model.weak)
        self.table = WeakPairTable(self.model)
        if optimum is None:
            if self.q % 2 == 0 and len(graph.edges) == comb(self.q, 2):
                optimum = EvenCliqueOptima(self.q)
            else:
                optimum = PlanarOptimalCuts(self.q, graph.edges)
        self.optimum = optimum
        odd = all(len(neighbors) % 2 for neighbors in graph.adj)
        if not odd and self.optimum.tied_vertices():
            raise ValueError("two old maximum-cut words differ at one vertex")
        self.method, self.copy_den, self.far_den = correction_odds(graph, method)
        self.far_slots = 1 << (self.q if self.method == "matching" else self.k)
        self.far_mass = Q(self.far_slots, self.far_den)
        index = {a: i for i, a in enumerate(self.model.weak)}
        self.groups = [sum(1 << index[a] for a in group) for group in graph.groups]
        reference = graph.base ^ self.model.center
        self.frame = sum(((reference >> (a - 1)) & 1) << i for a, i in index.items())
        cut = self.optimum.witness if self.optimum.count is None else self.optimum.unrank(0)
        self.ground = graph.point_word(cut)
        self.minimum = graph.baseline - self.length**2 * (len(graph.edges) - self.optimum.uncut)
        if self.model.loss(self.ground) != self.minimum:
            raise ValueError("old optimum and its measured physical lift disagree")

    @property
    def ground_count(self):
        if self.optimum.count is None:
            raise ValueError("counting requires the old optimum multiplicity")
        return self.optimum.count

    def template(self, cut):
        return self.frame ^ sum(mask for bit, mask in zip(cut, self.groups) if bit)

    def owner(self, local):
        relative = local ^ self.frame
        cut = tuple(int(2 * (relative & mask).bit_count() > self.length) for mask in self.groups)
        edits = local ^ self.template(cut)
        optimal = self.graph.cut_size(cut) == len(self.graph.edges) - self.optimum.uncut
        return cut, edits, optimal

    def near(self, size, optimal):
        return optimal and (self.method == "matching" or 2 * size < self.length)

    def envelope(self, edits, optimal):
        near = self.near(edits, optimal)
        if self.method == "subcubes" and not near:
            return Q(1, self.far_den)
        return Q(1, self.copy_den**edits * (1 if near else self.far_den))

    def trial(self, rng):
        with_count = self.optimum.count is not None
        far = weighted_index((self.optimum.count if with_count else 1, self.far_mass), rng)
        if far and not with_count and self.optimum.sample(rng) != self.optimum.sample(rng):
            return None
        if far and self.method == "subcubes":
            # This supplies the same copy-coin normalizer as in the ball proposal.
            if any(rng.randrange(self.copy_den + 1) == 0 for _ in range(self.k)):
                return None
            local = rng.getrandbits(self.k)
            _, edits, optimal = self.owner(local)
        else:
            if far:
                raw = rng.getrandbits(self.q)
                cut = tuple((raw >> i) & 1 for i in range(self.q))
            elif not with_count:
                cut = tuple(self.optimum.sample(rng))
            else:
                cut = self.optimum.unrank(rng.randrange(self.optimum.count))
            edits = sum((rng.randrange(self.copy_den + 1) == 0) << i for i in range(self.k))
            local = self.template(cut) ^ edits
            real_cut, _, optimal = self.owner(local)
            if real_cut != cut:
                return None
        size = edits.bit_count()
        if bool(far) == self.near(size, optimal):
            return None
        loss = self.table.loss(local) - self.minimum
        probability = self.model.ratio**loss / self.envelope(size, optimal)
        if coin(probability, rng):
            return self.table.port_word(local) ^ self.model.center
        return None

    def sample(self, rng):
        while True:
            mask = self.trial(rng)
            if mask is not None:
                return mask

    def truncated_counts(self, cutoff):
        counts = Counter()
        for cut in product((0, 1), repeat=self.q):
            optimal = self.graph.cut_size(cut) == len(self.graph.edges) - self.optimum.uncut
            if self.method == "subcubes" and not optimal:
                continue
            reference = self.template(cut)
            for size in range(cutoff + 1):
                if self.method == "subcubes" and 2 * size >= self.length:
                    break
                for sites in combinations(range(self.k), size):
                    local = reference ^ sum(1 << a for a in sites)
                    if self.owner(local)[0] == cut:
                        counts[self.table.loss(local) - self.minimum] += 1
        return counts

    def relative_sum(self, epsilon, *, known_count=None):
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must lie in (0,1]")
        ground = self.ground_count if known_count is None else known_count
        step = Q(self.k, self.copy_den)
        if step < 1:
            excess = step / (1 - step)
            far = self.far_mass * (1 + excess if self.method == "matching" else 1)
            if excess + far / ground <= epsilon:
                return Q(ground)
        if self.k * step > 1 or (self.method == "subcubes" and self.far_mass > epsilon * ground / 4):
            hist, _, minimum = energy_census(self.model, self.model.weak, self.model.center)
            assert minimum == self.minimum
            counts = {e - minimum: n for e, n in hist.items()}
        else:
            bound = (1 << self.q) * step / (1 - step)
            cutoff = 0
            while bound > epsilon * ground / 4 and cutoff < self.k:
                cutoff += 1
                bound *= step
            counts = self.truncated_counts(cutoff)
        assert counts[0] == ground
        if sum(n for e, n in counts.items() if e) * self.model.ratio <= epsilon * ground / 4:
            return Q(ground)
        return sum(n * self.model.ratio**e for e, n in counts.items())


class IsolatedNativeGenerator(BipartiteNativeGenerator):
    weak_solver = staticmethod(IsolatedCutLaw)


def transfer_relative_count(graph, uncut, epsilon, estimate, *, to_native, method=None):
    """Exchange relative counts given just the optimum value on the promised isolated instance."""
    epsilon = Q(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("relative tolerance must lie in (0,1]")
    mode, copy_den, far_den = correction_odds(graph, method)
    q, k = len(graph.groups), len(graph.model.weak)
    step = Q(k, copy_den)
    if step < 1:
        copy = 1 / (1 - step)
        far = Q(1 << (q if mode == "matching" else k), far_den)
        weak = copy + far * (copy if mode == "matching" else 1)
        if weak * (1 + graph.model.outside_tail) <= 1 + epsilon / 4:
            return estimate(epsilon / 4)
    target = len(graph.edges) - uncut
    words = [bits for bits in product((0, 1), repeat=q) if graph.cut_size(bits) == target]
    ground = len(words)
    if not ground:
        raise ValueError("no old word attains the supplied optimum value")
    if not to_native:
        return Q(ground)
    source = UniformOptimalCutSource(graph, words[0], lambda rng: rng.choice(words), isolated=True)
    law = IsolatedCutLaw(graph, optimum=source, method=mode)
    weak = SimpleNamespace(minimum=law.minimum, relative_sum=partial(law.relative_sum, known_count=ground))
    return graph.model.relative_orbit_sum(epsilon, weak)


def optimal_cut_from_full_draw(decoded, draw_full, uncut):
    """Condition complete native draws on the known optimum port score of an isolated-cut source."""
    graph = decoded.graph
    optimum = graph.baseline - graph.length**2 * (len(graph.edges) - uncut)
    while True:
        ports = decoded.read_ports(draw_full())
        if graph.model.loss(ports) == optimum:
            return graph.round_points(ports)
