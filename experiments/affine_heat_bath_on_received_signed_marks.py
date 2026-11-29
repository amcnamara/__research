"""One exact affine heat bath on the received signed marked-star equations."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction

from css_regular_recognition import linear_solve
from equality_sign_queries import rank
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, rename_marks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


PENALTY = Fraction(98303, 98305)**2


def power_bounds(value, exponent, bits):
    """Outward integer bounds for 2**bits times a probability raised to an integer."""
    scale = 1 << bits
    low = value.numerator * scale // value.denominator
    high = -(-value.numerator * scale // value.denominator)
    a = b = scale
    while exponent:
        if exponent & 1:
            a = a * low // scale
            b = -(-b * high // scale)
        low = low * low // scale
        high = -(-high * high // scale)
        exponent >>= 1
    return a, b


def all_closed(penalty, count, rng):
    """Exact compressed coin, including groups with millions of literal copies."""
    if count == 0:
        return True
    prefix = bits = 0
    guard = count.bit_length() + 5
    while True:
        prefix = (prefix << 16) | rng.getrandbits(16)
        bits += 16
        low, high = power_bounds(penalty, count, bits + guard)
        if (prefix + 1) << guard <= low:
            return True
        if prefix << guard >= high:
            return False


@dataclass(frozen=True)
class BondStep:
    word: int
    frozen: tuple
    retained_rank: int
    fresh_rank: int


class AffineMarkBath:
    def __init__(self, n, counts, penalty=PENALTY):
        """counts maps a distinct coefficient mask to its two signed multiplicities."""
        self.n = n
        self.penalty = Fraction(penalty)
        self.counts = dict(counts)
        if n < 0 or not 0 < self.penalty < 1:
            raise ValueError("invalid exterior dimension or per-failure penalty")
        for mask, pair in self.counts.items():
            if not 0 < mask < 1 << n or len(pair) != 2 or any(
                not isinstance(c, int) or c < 0 for c in pair
            ) or not sum(pair):
                raise ValueError("invalid signed multiplicity")
        self.rank = rank(self.counts)

    @classmethod
    def from_checks(cls, checks, penalty=PENALTY):
        votes = defaultdict(Counter)
        for mask, target in checks.ordered:
            votes[mask][target] += 1
        counts = {mask: (v[0], v[1]) for mask, v in votes.items()}
        return cls(len(checks.sampler.names), counts, penalty)

    def failures(self, word):
        return sum(counts[1 ^ ((mask & word).bit_count() % 2)]
                   for mask, counts in self.counts.items())

    def step(self, word, rng):
        if not 0 <= word < 1 << self.n:
            raise ValueError("the starting exterior does not fit the input")
        frozen = []
        for mask, counts in self.counts.items():
            value = (mask & word).bit_count() % 2
            if not all_closed(self.penalty, counts[value], rng):
                frozen.append(mask)
        fresh = rng.getrandbits(self.n)
        difference = fresh ^ word
        correction = linear_solve((a, (a & difference).bit_count() % 2) for a in frozen)
        retained = rank(frozen)
        return BondStep(fresh ^ correction, tuple(frozen), retained, self.rank - retained)


def native_heat_bath_word(printed, marks, sweeps, rng, penalty=PENALTY):
    """Start fair, use the literal retained exterior, and score both pivot orientations."""
    if sweeps < 1:
        raise ValueError("expected a positive sweep count")
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    inverse = {abs(name): v for v, name in mapping.items()}
    named = rename_marks(marks, inverse)
    checks = MarkedComparisons(rows, named, set(named))
    bath = AffineMarkBath.from_checks(checks, penalty)
    x = rng.getrandbits(bath.n)
    ranks = []
    for _ in range(sweeps):
        draw = bath.step(x, rng)
        x = draw.word
        ranks.append((draw.retained_rank, draw.fresh_rank))
    candidate = checks.sampler.score(x)
    word = _physical_word(printed, rows, decorated, mapping, candidate.word, candidate.errors)
    return word, candidate.errors, bath.failures(x), tuple(ranks)
