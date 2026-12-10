"""Test coherent prefix masses, arbitrary outside-column signs and complete SAT candidates."""

from fractions import Fraction
from itertools import product
from random import Random

from check_hidden_primary_bits_after_merged_sat_measurements import complete_distribution, read_back, walsh
from check_merged_phase_reports_on_signed_sat_formulas import MergedFile
from check_returned_two_phase_words_on_received_sat_formulas import permuted, raw_digest
from coherent_column_prefixes_for_affine_sat_reports import CoherentPrefixReader, permits_rank
from estimating_fourier_agreement_from_paired_signed_star_queries import combine
from forward_projected_words_after_two_sat_phase_tables import image
from quantum_source_fingerprint import character
from reading_projected_phase_words_with_quadratic_collision_rows import QuadraticRow
from received_projected_sat_words_on_hidden_and_large_fibers import two_address_formula
from received_two_phase_sat_shift_formulas import paired_quadratic


class SingleFirstFlip(MergedFile):
    def first_bit(self, x, y):
        return super().first_bit(x, y) ^ (x == 0)


def exact_prefixes():
    n, width = 16, 4
    def quad(v):
        return ((v & 5) == 5) ^ ((v & 10) == 10) ^ ((v & 11).bit_count() % 2)
    fitted = QuadraticRow(width, quad)
    rng = Random(31912)
    tests, disagreements = 0, 0
    for _ in range(3):
        first = [[rng.choice((-1, 1)) for _ in range(n)] for _ in range(n)]
        # Use direct D and two separate integer transforms for the actual ideal mass.
        for u in (0, 3, 7, 12):
            coeff = [sum(first[y][x] * character(u, x) for x in range(n)) for y in range(n)]
            middle = walsh(coeff)
            actual = walsh(v * (1 - 2 * quad(i)) for i, v in enumerate(middle))
            signed = [[fitted.dual(y) * character(x, u) * first[y][x] for x in range(n)] for y in range(n)]
            masks = (5, 10, 15, 0)
            for depth in range(len(masks) + 1):
                rows = masks[:depth]
                for c in range(1 << depth):
                    mass = sum(Fraction(v ** 2, n ** 5) for b, v in enumerate(actual) if image(b, rows) == c)
                    independent = shared = 0
                    for k in range(1 << depth):
                        shift = combine([fitted.shift(row) for row in rows], k)
                        sign = character(c, k)
                        for y in range(n):
                            other = y ^ shift
                            independent += sign * sum(signed[y]) * sum(signed[other])
                            shared += sign * sum(a * b for a, b in zip(signed[y], signed[other], strict=True))
                    assert Fraction(independent, n ** 3 * (1 << depth)) == mass
                    disagreements += Fraction(shared, n ** 2 * (1 << depth)) != mass
                    tests += 1
    assert disagreements > 0
    print('independent-x prefix identities', tests, 'shared-x differences', disagreements, flush=True)


def true_reports(read, target):
    """Trace the two genuine phase layers, grouping only the identical outside D rows."""
    size, half = 1 << read.width, read.width // 2
    origin = read.first_bit(0, 0)
    left = walsh(1 - 2 * read.first_bit(x, 0) for x in range(size))
    right = [1 - 2 * (read.first_bit(0, y) ^ origin) for y in range(size)]
    middle = walsh(right)
    inside = set(read.plane)
    outside = set(range(size)) - inside
    assert len(inside) == 4 and all(left)
    tail_squares = sum(left[u] ** 2 for u in outside)
    tail_pairs = sum(left[u] * left[u ^ 3] for u in outside)
    assert Fraction(tail_squares, size ** 2) == Fraction(4 * (size - 4), size ** 2)
    special = {u: walsh(v * (1 - 2 * read.second_bit(u, z)) for z, v in enumerate(middle)) for u in inside}
    z, high = target
    total = 0
    for b in range(high << half, (high + 1) << half):
        squares = sum((left[u] * special[u][b]) ** 2 for u in inside)
        pairs = sum(left[u] * left[u ^ 3] * special[u][b] * special[u ^ 3][b] for u in inside)
        total += squares + (1 - 2 * z) * pairs + size ** 2 * (tail_squares + (1 - 2 * z) * tail_pairs)
    mass = Fraction(total, 2 * size ** 5)
    if read.width == 8:
        full = complete_distribution(read)
        physical = sum(val for (a, b), val in zip(product(range(size), repeat=2), full, strict=True)
                       if b >> half == high and image(a, (3,)) == z)
        assert Fraction(physical, size ** 6) == mass
    density = sum(Fraction(left[u] ** 2, size ** 2 * (1 << half))
                  for u in inside if (u ^ read.translation) & 1)
    return mass, Fraction(tail_squares, size ** 2), density


def signed_example(width, a, high, seed, corrupt=False):
    size = 1 << width
    fiber = 1 << (width // 2)
    raw = permuted(two_address_formula(width, a, high * (fiber + 1), [(-1, 2)], corrupt=corrupt), seed)
    read = SingleFirstFlip(raw, 'dispersed')
    target = ((a & 3).bit_count() % 2, high)
    mass, outside, density = true_reports(read, target)
    assert mass >= Fraction(3, 4)
    # Only forward signs and numerical resource bounds go into the reader.
    reader = CoherentPrefixReader(width, read.first_bit, read.second_bit, Fraction(1, fiber))
    found = reader.merged_reports([1 << j for j in range(width // 2, width)], 0, lambda _: ((3,), 0),
                                  Fraction(3, 4), density, outside, 4, Random(7812))
    assert target in found and set(reader.columns) >= read.plane
    costs = {}
    for report in sorted(found):
        cost, word = read.complete_report(report)
        costs[report] = read_back(raw, word)
        assert cost == costs[report]
    assert min(costs.values()) == costs[target] == int(corrupt)
    print('all frequencies occupied', width, size, 'raw', len(raw), raw_digest(raw)[:12],
          'mass', mass, 'outside', outside, 'density', density, 'actual costs', costs,
          'counted forward reads', dict(reader.tables.reads), 'contractions', dict(reader.reads), flush=True)
    return len(costs), len(raw) * len(costs)


def rank_boundary():
    width = 4
    n = 1 << width
    first = lambda x, _y: int(x == 0)
    second = lambda u, v: (1 ^ paired_quadratic(v, width)) if u == 0 else 0
    # The first-column spectrum is (14,-2,...,-2); D reverses just its first sign at v=0.
    state = walsh([-14] + [-2] * (n - 1))
    mass = Fraction(sum(a ** 2 for i, a in enumerate(state) if not (i & 1)), n ** 3)
    assert mass == Fraction(23, 32)
    rho, outside = Fraction(2, 3), Fraction(15, 64)
    assert not permits_rank(rho, 0, 1, 1) and permits_rank(rho, outside, 1, 1)
    read = CoherentPrefixReader(width, first, second, 0)
    result = read.merged_reports((), 0, lambda _: ((1, 1, 0), 3), rho, 0, outside, 1, Random(4109))
    assert result == {(3, 0), (0, 0)}
    print('positive-rank target', mass, 'outside', outside, 'dependent observed names', sorted(result), flush=True)


if __name__ == '__main__':
    exact_prefixes()
    rank_boundary()
    totals = [signed_example(8, 158, 7, 521489), signed_example(12, 2935, 51, 649352),
              signed_example(8, 157, 12, 521918, True)]
    print('verified complete words and literal evaluations', tuple(map(sum, zip(*totals, strict=True))))
