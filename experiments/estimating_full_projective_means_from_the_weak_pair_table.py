"""Deterministic weak-pair mean estimates and their witnesses on complete native prints."""

from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from math import ceil

from collinear_ports_in_projective_quartet_assemblies import MarkedLineTransfer
from cyclic_quotient_descent import divide, mul
from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource
from marked_temperature_response_of_native_parity_rows import COLD, parity_polynomials
from projective_line_native_profiles import recognize_quartets
from recovering_signed_five_row_paths import recover_printed_junctions
from relative_quotient_padding import irreducible
from sampling_signed_projective_line_quartets import complete_minimum_source_word
from transporting_full_projective_laws_through_weak_sites import measured_model
from winding_at_signed_five_row_junctions import floor_log2


@dataclass(frozen=True)
class MeanEstimate:
    value: Q
    radius: Q
    port_word: int
    port_loss: int
    excess_bound: Q | None
    method: str


def energy_census(model, sites, center):
    """Enumerate a subcube by changing just one syndrome column each step."""
    word = center
    errors = model.g.syndrome(word) ^ model.signs
    best_word, best_loss = word, errors.bit_count()
    counts = Counter()
    for step in range(1 << len(sites)):
        if step:
            point = sites[(step & -step).bit_length() - 1]
            word ^= 1 << (point - 1)
            errors ^= model.g.stars[point]
        loss = errors.bit_count()
        counts[loss] += 1
        if loss < best_loss:
            best_word, best_loss = word, loss
    return counts, best_word, best_loss


def thermal_mean(counts, ratio):
    base = min(counts)
    weights = [(e, n * ratio ** (e - base)) for e, n in counts.items()]
    return sum(e * weight for e, weight in weights) / sum(weight for _, weight in weights)


class WeakPairTable:
    def __init__(self, model):
        if not model.sum_free:
            raise ValueError("a triple inside the weak set requires a cubic interaction")
        self.model = model
        self.size = len(model.weak)
        self.base = model.errors.bit_count()
        degree = model.g.order // 2 - 1
        self.margins = [degree - 2 * model.degrees[a] for a in model.weak]
        self.pairs = [[0] * self.size for _ in model.weak]
        self.negative = [0] * self.size
        for i in range(self.size):
            for j in range(i + 1, self.size):
                sign = model.pair_sign(i, j)
                self.pairs[i][j] = self.pairs[j][i] = sign
                if sign < 0:
                    self.negative[i] |= 1 << j
        self.fields = [m - sum(row) for m, row in zip(self.margins, self.pairs)]

    def loss(self, mask):
        count = mask.bit_count()
        total = self.base - count * (count - 1)
        sites = mask
        while sites:
            bit = sites & -sites
            index = bit.bit_length() - 1
            total += self.margins[index] + 4 * (self.negative[index] & mask).bit_count()
            sites ^= bit
        return total

    def port_word(self, mask):
        changes = sum(((mask >> i) & 1) << (a - 1) for i, a in enumerate(self.model.weak))
        return self.model.center ^ changes

    def sequential_word(self, sample, guesses, order, sample_count):
        """Round against exact earlier spins and a shared estimate of the unseen optimal spins."""
        past = self.fields.copy()
        mask = 0
        for i, row in enumerate(self.pairs):
            later = sum(weight * row[j] * guesses[j] for j, weight in sample if j > i)
            spin = 1 if sample_count * past[i] + order * later >= 0 else -1
            if spin < 0:
                mask |= 1 << i
            for j in range(i + 1, self.size):
                past[j] += row[j] * spin
        return mask

    def near_minimum(self, delta):
        delta = Q(delta)
        if delta <= 0:
            raise ValueError("the additive pair tolerance must be positive")
        k = self.size
        if not k:
            return self.model.center, self.base, Q(0)
        order = 1 << (k - 1).bit_length()
        sample_count = ceil((Q(order, k) / delta) ** 2)
        if sample_count >= k:
            best = min(range(1 << k), key=self.loss)
            return self.port_word(best), self.loss(best), Q(0)
        modulus = irreducible(order.bit_length() - 1)
        best, best_loss = 0, self.base
        for a in range(order):
            products = [divide(mul(a, j), modulus)[1] for j in range(sample_count)]
            for b in range(order):
                sites = Counter(value ^ b for value in products if (value ^ b) < k)
                sample = list(sites.items())
                for guess in range(1 << len(sites)):
                    spins = {j: 1 - 2 * ((guess >> h) & 1) for h, j in enumerate(sites)}
                    word = self.sequential_word(sample, spins, order, sample_count)
                    loss = self.loss(word)
                    if loss < best_loss:
                        best, best_loss = word, loss
        return self.port_word(best), best_loss, delta * k**2


def estimate_port_mean(model, epsilon):
    epsilon = Q(epsilon)
    if not 0 < epsilon <= 1 or not model.sum_free:
        raise ValueError("the weak-pair estimate needs a sum-free cut and tolerance in (0,1]")
    k = len(model.weak)
    budget = epsilon * (k + 1) ** 2
    outside = len(model.g.lines) * min(Q(1), Q(len(model.strong), model.den))
    if 2 * outside > budget:
        free = [a for a in range(1, model.g.order) if a & (a - 1)]
        counts, word, loss = energy_census(model, free, 0)
        return MeanEstimate(thermal_mean(counts, model.ratio), Q(0), word, loss, Q(0), "full orbit census")
    bits = floor_log2(1 / model.ratio)
    entropy = Q(k, bits) if bits else Q(k) / (1 - model.ratio)
    if 2 * entropy > budget:
        counts, word, loss = energy_census(model, model.weak, model.center)
        return MeanEstimate(thermal_mean(counts, model.ratio), outside, word, loss, Q(0), "weak thermal census")
    word, loss, excess = WeakPairTable(model).near_minimum(epsilon / 2)
    return MeanEstimate(Q(loss), max(entropy, excess) + outside, word, loss, excess, "weak pair optimization")


class NativeWeakPairMean:
    def __init__(self, geometry, signs, ratio, base_mean, contrast, rows_per_line, complete):
        self.geometry, self.signs = geometry, signs
        self.base_mean, self.contrast = base_mean, contrast
        self.row_count = rows_per_line * len(geometry.lines)
        self.complete = complete
        self.model = None if ratio == 1 else measured_model(geometry, signs, ratio, require_pairs=True)

    @classmethod
    def joined(cls, source, t=COLD):
        transfer = MarkedLineTransfer(4, source.decorated, Q(t))
        mu, nu = transfer.mean
        return cls(source.geometry, source.signs, transfer.ratio, mu, nu - mu,
                   transfer.physical_rows, source.complete_at_ports)

    @classmethod
    def single(cls, rows, decorated=False, t=COLD, coordinates=None):
        t = Q(t)
        if not 0 < t <= 1:
            raise ValueError("the physical activity must lie in (0,1]")
        rows = tuple(tuple(row) for row in rows)
        geometry, names, signs = recognize_quartets(rows)
        good, bad, mu, contrast = parity_polynomials(decorated).evaluate(t)

        def complete(port):
            sources = {v: (port >> (a - 1)) & 1 for a, v in enumerate(names) if a}
            word = complete_minimum_source_word(rows, decorated, sources)
            if coordinates is None:
                return word
            return {abs(v): word[a] ^ (v < 0) for a, v in coordinates.items()}

        return cls(geometry, signs, bad / good, mu, contrast, 4 * (19 + 6 * int(decorated)), complete)

    @classmethod
    def from_printed(cls, printed, t=COLD, *, joined=True):
        if joined:
            return cls.joined(ProjectivePortSource.from_printed(printed), t)
        rows, decorated, coordinates = recover_printed_junctions(printed)
        return cls.single(rows, decorated, t, coordinates)

    def estimate(self, epsilon):
        if not 0 < Q(epsilon) <= 1:
            raise ValueError("the additive tolerance must lie in (0,1]")
        if self.model is None:
            return MeanEstimate(Q(1, 8), Q(0), 0, self.signs.bit_count(), None, "uniform microscopic law")
        raw = estimate_port_mean(self.model, epsilon)
        mu = (len(self.geometry.lines) * self.base_mean + self.contrast * raw.value) / self.row_count
        return replace(raw, value=mu, radius=abs(self.contrast) * raw.radius / self.row_count)
