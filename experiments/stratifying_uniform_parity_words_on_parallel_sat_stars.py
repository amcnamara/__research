"""Draw both uniform parity marginals while controlling the sum across received star cells."""

from bisect import bisect_right
from fractions import Fraction
from math import ceil, comb, lcm

from coupling_disjoint_sat_stars_at_fixed_bundle_parities import MatchedFiberRepair
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from uniform_parity_prices_on_planted_parallel_sat_stars import parity, received_four_sign_prices


def shell_weights(p):
    weights = [0] * 16
    for i in range(16):
        for j in range(16):
            if (i + j) % 2 == p:
                weights[min(i, j)] += comb(15, i) * comb(15, j)
    return tuple(Fraction(weight, 2**29) for weight in weights)


def lower_shells(weights, mass):
    if not 0 < mass < 1:
        raise ValueError("the common branch must have probability strictly between zero and one")
    remaining = mass
    good, other = [], []
    for weight in weights:
        part = min(weight, remaining)
        remaining -= part
        good.append(part / mass)
        other.append((weight - part) / (1 - mass))
    return tuple(good), tuple(other)


def maximum_limiting_passage(weights, threshold):
    """Largest mass with lower-tail conditional mean at most the per-cell threshold."""
    mass = cost = Fraction()
    for z, weight in enumerate(weights):
        if cost + z * weight > (mass + weight) * threshold:
            return mass + (threshold * mass - cost) / (z - threshold)
        mass += weight
        cost += weight * z
    return mass


def cyclic_shell_bound(weights, cells):
    return sum(ceil(cells * sum(weights[level:])) for level in range(1, len(weights)))


def cyclic_shells(weights, cells, rng):
    denominator = lcm(cells, *(w.denominator for w in weights))
    ends = []
    so_far = 0
    for w in weights:
        so_far += int(w * denominator)
        ends.append(so_far)
    if so_far != denominator:
        raise ArithmeticError("the shell probabilities must sum to one")
    start = rng.randrange(denominator)
    return [bisect_right(ends, (start + i*(denominator//cells)) % denominator) for i in range(cells)]


def named_bank_slice(cell, i, j, rng):
    """Return both shores at prescribed vulnerable counts, uniform within each bank."""
    banks = cell.bijection[:15], cell.bijection[15:]
    left = cell.section
    for bank, k in zip(banks, (i, j), strict=True):
        for site, _, _ in rng.sample(bank, k):
            left ^= 1 << site
    right = sum(((left >> i & 1) ^ flip) << j for i, j, flip in cell.bijection)
    return left | right


def draw_cell(cell, p, z, rng):
    choices = [(i, j, comb(15, i) * comb(15, j)) for i in range(16) for j in range(16)
               if min(i, j) == z and (i + j) % 2 == p]
    rank = rng.randrange(sum(w for _, _, w in choices))
    for i, j, count in choices:
        if rank < count:
            return named_bank_slice(cell, i, j, rng)
        rank -= count
    raise ArithmeticError("sample rank exceeds its shell")


class StratifiedParitySampler:
    def __init__(self, printed, addresses, centers, physical, good_mass):
        self.native = LastCellNativeWords(printed)
        solver = MatchedFiberRepair(self.native, addresses, centers)
        self.baseline, self.cells = received_four_sign_prices(solver, physical)
        incoming = solver.named.canonical(physical)
        types = {(cell.unary_stars, parity((cell.section ^ incoming) &
                                           solver.named.free[cell.constrained_group]))
                 for cell in self.cells}
        if len(types) != 1:
            raise ValueError("the stratified class requires the same contact count and vulnerable parity")
        self.unary, self.p = types.pop()
        self.pinned = incoming & solver.named.fiber.pinned
        self.mass = Fraction(good_mass)
        self.good, self.other = lower_shells(shell_weights(self.p), self.mass)
        self.good_bound = self.baseline + (1 + self.unary) * cyclic_shell_bound(self.good, len(self.cells))

    def draw(self, rng):
        good = rng.randrange(self.mass.denominator) < self.mass.numerator
        weights = self.good if good else self.other
        shells = cyclic_shells(weights, len(self.cells), rng)
        word = self.pinned
        for cell, z in zip(self.cells, shells, strict=True):
            word |= draw_cell(cell, self.p, z, rng)
        loss, full = self.native.complete(word)
        if loss != self.baseline + (1 + self.unary) * sum(shells):
            raise ArithmeticError("the returned physical completion has an unexpected cost")
        return good, loss, full
