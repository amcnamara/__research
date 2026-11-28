"""Compare the five threshold masses with the joint geometry/private-word histogram."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_walls_on_three_frustrated_triangle_laps import layout
from four_phase_native_triangle_laps import FourPhaseLaps
from four_phase_threshold_counts import phase_counts, sample_sector
from walls_on_three_frustrated_triangle_laps import PATTERNS


MODES = ("open", "closed", "printed")
SECTORS = (0, 1, 2, 3, None)


def record_bits(law, records):
    """Place every named even triple into its three physical positions."""
    return law.alternating ^ sum(
        bit << position
        for record, row in zip(records, law.positions, strict=True)
        for bit, position in zip(PATTERNS[record], row, strict=True)
    )


def decode(law, b, h):
    records = []
    votes = Counter()
    for row in law.positions:
        pattern = tuple(((b >> i) ^ i) & 1 for i in row)
        record = PATTERNS.index(pattern)
        records.append(record)
        if all((b ^ h) & (1 << i) for i in row if i % law.n):
            votes[record] += 1
    sector = next((s for s in votes if 2 * votes[s] > law.n), None)
    return records, sector


def full_histograms(law):
    histograms = {mode: Counter() for mode in MODES}
    for b, h, sector in law.enumerate_words():
        for mode, histogram in histograms.items():
            histogram[sector, law.exponents(b, h, mode)] += 1
    for mode, histogram in histograms.items():
        assert sum(histogram.values()) == 32**law.n
        expected = dict.fromkeys(SECTORS, 0)
        for (sector, energy), count in histogram.items():
            expected[sector] += count * law.integer_weight(*energy)
        assert phase_counts(law, mode=mode) == expected, mode
    return 32**law.n


def restricted_words(law, records, private):
    record_choices = [(records[v],) if v in records else range(4) for v in range(law.n)]
    free = [i for i in range(law.length) if i not in private]
    base = sum(bit << i for i, bit in private.items())
    states = [base | sum(bit << i for i, bit in zip(free, values, strict=True))
              for values in product(range(2), repeat=len(free))]
    for row in product(*record_choices):
        b = record_bits(law, row)
        for h in states:
            decoded, sector = decode(law, b, h)
            assert tuple(decoded) == row
            yield b, h, sector


def pinned_cases(law):
    n = law.n
    tie = [2] * (n // 2) + [3] * (n // 2)
    # A bare majority includes the triangle at the first position. Reversing
    # its start flag would destroy the majority if that flag were counted.
    majority = [1] * n
    for v in [v for v in range(n) if v != law.order[0] // 3][:n // 2 - 1]:
        majority[v] = 0
    b = record_bits(law, majority)
    h = law.mask ^ b ^ law.starts
    full = {i: h >> i & 1 for i in range(law.length)}
    interior = next(i for v, row in enumerate(law.positions) if majority[v] == 1
                    for i in row if i % n)
    broken = {**full, interior: 1 - full[interior]}
    assert decode(law, b, h)[1] == 1
    assert decode(law, b, h ^ (1 << interior))[1] is None
    records = dict(enumerate(majority))
    return (
        ("tie", dict(enumerate(tie)), {i: bit for i, bit in full.items() if i % 3}, {None}),
        ("start flags", records, full, {1}),
        ("lost interior vote", records, broken, {None}),
        ("one private bit", records, {i: bit for i, bit in full.items() if i != 0}, {1}),
        ("record and private pins", {v: s for v, s in records.items() if v >= 2},
         {i: bit for i, bit in full.items() if i not in (0, interior, n + 1, 2 * n - 1)}, None),
    )


def pinned_checks(law, seed):
    rng = Random(seed)
    words = mass_checks = draws = empty = 0
    for name, records, private, support in pinned_cases(law):
        pairs = list(restricted_words(law, records, private))
        words += len(pairs)
        positive = {sector for _, _, sector in pairs}
        if support is not None:
            assert positive == support
        for mode in MODES:
            expected = dict.fromkeys(SECTORS, 0)
            for b, h, sector in pairs:
                expected[sector] += law.integer_weight(*law.exponents(b, h, mode))
            evidence = dict(mode=mode, records=records, private=private)
            assert phase_counts(law, **evidence) == expected, (name, mode)
            mass_checks += len(SECTORS)
            for sector in positive:
                pair = sample_sector(law, sector, rng, **evidence)
                assert (*pair, sector) in pairs, (name, mode, sector)
                draws += 1
            if name in ("tie", "lost interior vote"):
                try:
                    sample_sector(law, 1, rng, **evidence)
                except ValueError:
                    empty += 1
                else:
                    raise AssertionError((name, mode, "empty sector accepted"))
    return words, mass_checks, draws, empty


class FixedRank:
    def __init__(self, rank, total):
        self.rank = rank
        self.total = total
        self.calls = 0

    def randrange(self, stop):
        assert self.calls == 0 and stop == self.total
        self.calls += 1
        return self.rank


def rank_boundaries(law):
    """Check both end ranks of every atom in a pinned mixed-sector example."""
    _, complete_records, complete_private, _ = pinned_cases(law)[1]
    v = max(i for i, value in complete_records.items() if value == 1)
    interior = next(i for i in law.positions[v] if i % law.n)
    records = {i: a for i, a in complete_records.items() if i != v}
    private = {i: a for i, a in complete_private.items() if i not in (0, interior)}
    # restricted_words iterates record tuples first and private tuples next,
    # each in increasing physical-index lexicographic order.
    pairs = list(restricted_words(law, records, private))
    assert {sector for _, _, sector in pairs} == {1, None}
    checks = 0
    for mode in MODES:
        for sector in (1, None):
            atoms = [(b, h, law.integer_weight(*law.exponents(b, h, mode)))
                     for b, h, owner in pairs if owner == sector]
            total = sum(mass for _, _, mass in atoms)
            offset = 0
            for b, h, mass in atoms:
                for rank in (offset, offset + mass - 1):
                    tape = FixedRank(rank, total)
                    assert sample_sector(law, sector, tape, mode, records, private) == (b, h)
                    assert tape.calls == 1
                    checks += 1
                offset += mass
    return checks


def wall_certificates(law):
    """Reconstruct legal geometries from open-lap starts and nonstart wall positions."""
    assert ((1 + Fraction(1, 128)) * (1 + Fraction(1, 1024))) ** 48 < 2
    total = 0
    for row in product(range(4), repeat=law.n):
        b = record_bits(law, row)
        walls = law.mask & ~law.starts & ~(b ^ law.previous(b, True))
        w = walls.bit_count()
        restored = b & law.starts
        for i in range(law.length):
            if i % law.n:
                bit = 1 ^ ((restored >> (i-1)) & 1) ^ ((walls >> i) & 1)
                restored |= bit << i
        assert restored == b
        largest = max(Counter(row).values())
        if 2 * largest > law.n:
            assert law.n - largest <= 14*w <= 28*w
        else:
            assert law.n <= 30*w <= 58*w
        total += 1
    return total


if __name__ == "__main__":
    cold = FourPhaseLaps(layout(4, 73))
    print("Joint words compared at all three boundary conditions", full_histograms(cold))
    for law, seed in ((cold, 29187), (FourPhaseLaps(layout(8, 318), penalty_bits=2), 41663)):
        print("Triangles, pinned words, threshold masses, sector draws, empty rejections",
              law.n, *pinned_checks(law, seed))
        print("Conditional atom interval endpoints checked", rank_boundaries(law))
        print("Geometries reconstructed and checked against both wall certificates", wall_certificates(law))
