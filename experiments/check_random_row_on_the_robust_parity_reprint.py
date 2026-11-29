"""Check the random parity-row readout and the size-only coarse score on native reprints."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

from native_reprint_of_robust_matching_losses import native_parity_weights, raw_parity_rows
from parity_scores_at_five_row_junctions import positive_log2_bounds, thermal_table
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_pair_summaries_on_affine_sat import clauses_for


def literal_corner(clause):
    return sum(int(lit < 0) << j for j, lit in enumerate(clause))


def old_formula(yes):
    # The two scopes share variables 1 and 2. Move four corners between the
    # scopes in the YES print, preserving all global signed corner counts.
    clauses = []
    for last in (3, 4):
        changes = {0: 4, 5: 1} if last == 3 else {4: 0, 1: 5}
        for original in range(8):
            corner = changes.get(original, original) if yes else original
            names = (1, 2, last)
            clauses.append(tuple(-v if corner >> j & 1 else v for j, v in enumerate(names)))
    return clauses


def old_loss(clauses, word):
    return sum(not any(((word >> (abs(v) - 1)) & 1) ^ (v < 0) for v in clause)
               for clause in clauses)


def miniature():
    # Two quartets share one twin pair. The second quartet has odd total charge.
    rows = [(1, 3, 5), (2, 4, 5), (2, 3, 6), (1, 4, 6),
            (1, 7, 9), (2, 8, 9), (2, 7, 10), (1, 8, 10)]
    charges = (0, 1, 1, 0, 0, 1, 0, 0)
    packets = [clauses_for((row,), charge) for row, charge in zip(rows, charges)]
    corners = [[literal_corner(clause) for clause in packet] for packet in packets]
    histograms = [Counter() for _ in rows]
    words_by_loss = Counter()
    for word in range(1 << 10):
        values = [sum(((word >> (v - 1)) & 1) << j for j, v in enumerate(row))
                  for row in rows]
        failed = sum(value in forbidden for value, forbidden in zip(values, corners))
        assert failed == sum((value.bit_count() & 1) ^ charge
                             for value, charge in zip(values, charges))
        words_by_loss[failed] += 1
        for row_hist, value in zip(histograms, values):
            row_hist[failed, value] += 1

    pair_checks = 0
    for decorated in (False, True):
        table = thermal_table(decorated)
        good, bad = native_parity_weights(decorated)
        for forbidden, charge in zip(corners, charges):
            for value in range(8):
                actual = prod(table[(value ^ z).bit_count()] for z in forbidden)
                assert actual == (bad if (value.bit_count() & 1) != charge else good)
        for copies in (1, 2):
            n, d = (bad / good).as_integer_ratio()
            weights = {h: n ** (h * copies) * d ** ((len(rows) - h) * copies)
                       for h in words_by_loss}
            total = sum(weights[h] * count for h, count in words_by_loss.items())
            sum_bad = 0
            for charge, counts in zip(charges, histograms):
                mass = [sum(counts[h, value] * weights[h] for h in weights)
                        for value in range(8)]
                assert sum(mass) == total
                for width in (1, 2):
                    for positions in combinations(range(3), width):
                        marginal = [0] * (1 << width)
                        for value, weight in enumerate(mass):
                            out = sum(((value >> pos) & 1) << j for j, pos in enumerate(positions))
                            marginal[out] += weight
                        assert all((1 << width) * w == total for w in marginal)
                        pair_checks += 1
                parity_mass = [sum(w for v, w in enumerate(mass) if v.bit_count() % 2 == p)
                               for p in (0, 1)]
                assert all(4 * w == parity_mass[v.bit_count() % 2] for v, w in enumerate(mass))
                sum_bad += parity_mass[1 ^ charge]
            assert sum_bad == sum(h * weights[h] * count for h, count in words_by_loss.items())
            # Include the actual anchor and pad scale; compare the rounded score
            # to the true, exactly enumerated partition on the miniature.
            or_rows = 4 * copies * len(rows)
            scale = (1 << (or_rows + 1)) * good ** (copies * len(rows))
            partition = scale * Fraction(total, d ** (copies * len(rows)))
            predicted = floor_log(scale)
            assert 2 ** predicted <= scale < 2 ** (predicted + 1)
            # The miniature has no side-thirteen sparsity guarantee. Only
            # its generic residual bounds apply here.
            assert Fraction(2) ** (predicted - 253*copies*min(words_by_loss)) < partition
            assert partition < Fraction(2) ** (predicted + 1 + 10)
    return pair_checks


def floor_log(value):
    power = value.numerator.bit_length() - value.denominator.bit_length()
    return power if value >= Fraction(2) ** power else power - 1


@cache
def log_good_interval(decorated):
    good, _ = native_parity_weights(decorated)
    grid = 1 << 40
    lo = int(good * grid)
    return (positive_log2_bounds(Fraction(lo, grid))[0],
            positive_log2_bounds(Fraction(lo + 1, grid))[1])


def constants(m, gates, s):
    assert 2*m <= gates <= 5*m and 496*gates <= s <= 4*9980*m
    yes_mean = (40 + Fraction(14*9980, 1 << 20)) * m / 242
    midpoint = Fraction(17*m, 96)
    assert yes_mean < Fraction(m, 6) < midpoint < Fraction(3*m, 16)
    assert min(midpoint - yes_mean, Fraction(3*m, 16) - midpoint) / s > Fraction(1, 1 << 22)
    assert Fraction(1, 96*39920) > Fraction(1, 1 << 22)
    floors = []
    for decorated in (False, True):
        good, bad = native_parity_weights(decorated)
        assert Fraction(1, 1 << 253) < bad/good < Fraction(1, 1 << 252)
        lo, hi = log_good_interval(decorated)
        for copies in (1, 2, 7):
            printed = 4*copies*s
            floor_lo = (printed + 1 + copies*s*lo).__floor__()
            floor_hi = (printed + 1 + copies*s*hi).__floor__()
            assert floor_lo == floor_hi
            floors.append(floor_lo)
            assert 4*gates + Fraction(2*m, 8) <= Fraction(33*gates, 8)
            possible_negative = 253*copies*Fraction(33*gates, 8)
            upper = Fraction(3*s, 2) + 1
            assert possible_negative <= Fraction(8349*printed, 15872)
            assert printed >= 3968 and max(upper, possible_negative) < Fraction(53*printed, 100)
    return floors


def full_layout(yes):
    old = old_formula(yes)
    lift = RobustMatchingLift(old, 13)
    n = 2 * lift.fibers
    # Transpose the sixteen actual encoded words. XOR evaluates every original
    # assignment in parallel directly against the printed signed parity rows.
    encoded = [lift.encode({j: (x >> (j - 1)) & 1 for j in range(1, 5)})
               .to_bytes((n + 7)//8, "little") for x in range(16)]
    site_masks = [sum(((w[j//8] >> (j % 8)) & 1) << i for i, w in enumerate(encoded))
                  for j in range(n)]
    shores = {}
    for module in lift.modules:
        for j, cells in enumerate(module):
            for f in cells:
                assert shores.setdefault(f, j) == j
    corner_counts = Counter()
    discrepancy_masks = Counter()
    s = 0
    for sites, rhs in raw_parity_rows(lift):
        assert {shores[(v-1)//2] for v in sites} == {0, 1, 2}
        a, b, c = (site_masks[v-1] for v in sites)
        discrepancy_masks[(a ^ b ^ c) ^ (65535 if rhs else 0)] += 1
        corner_counts[rhs] += 1
        s += 1
    # A simultaneous flip of any two shores preserves every row's thermal
    # weight. This explicitly checks its four-element action on each corner.
    for corner in range(8):
        orbit = [corner ^ delta for delta in (0, 3, 5, 6)]
        for i, j in combinations(range(3), 2):
            assert {((v >> i) & 1, (v >> j) & 1) for v in orbit} == {(0,0),(0,1),(1,0),(1,1)}
    m, gates = len(old), len(lift.gates)
    loss = [old_loss(old, x) for x in range(16)]
    assert min(loss) == (0 if yes else 2)
    assert sum(loss) * 8 == 16*m and 2*n <= 3*s
    for x, ordinary in enumerate(loss):
        h = sum(cnt for mask, cnt in discrepancy_masks.items() if mask >> x & 1)
        assert h - 4*gates == 2*ordinary
    forbidden = Counter()
    for rhs, nr in corner_counts.items():
        for clause in clauses_for(((1, 2, 3),), rhs):
            forbidden[literal_corner(clause)] += nr
    assert sum(forbidden.values()) == 4*s
    report = (m, gates, s, n, constants(m, gates, s))
    return report, Counter(map(literal_corner, old)), forbidden


if __name__ == "__main__":
    print("Exact within-row marginal checks on both kernels at one and two copies:", miniature())
    constants(1, 2, 992)  # Smallest S_L in the universal floor allowance.
    constants(1, 5, 39920)  # Worst normalized random-row margin.
    yes, no = full_layout(True), full_layout(False)
    assert yes == no
    print("Matched layouts (m, G, parity rows, raw names, rounded scores):", yes[0])
    print("Reprinted forbidden-corner multiplicities:", dict(sorted(yes[2].items())))
