"""Single-bit exit boundaries and genuine microscopic heat baths on the signed matching print."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod
from random import Random

from check_native_collision_penalties import integer_table, true_count, weight
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from flat_literal_corners_on_matching_gates import flat_guarded_cnf
from native_clocks_on_matching_penalties import (
    clock_probability, completed_start, native_clock_rows, one_site_boundary, swap_equal_matching_fibers,
)
from native_collision_penalties import NativeCollisionPenalties
from parity_scores_at_five_row_junctions import COLD, thermal_table
from temperature_prices_on_matching_collisions import TemperaturePrices


def literal_boundary(clauses):
    lift, mark, evaluate = flat_guarded_cnf(clauses, 2, 1)
    rows = tuple(lift.signed_rows())
    raw = lift.raw_witness(evaluate(0))
    errors = tuple(i for i, row in enumerate(rows) if true_count(row, raw) % 2 == 0)
    assert errors == lift.matching(evaluate(0)) and mark not in errors
    neighbors, reference = one_site_boundary(rows, errors)
    scopes = [tuple(map(abs, row)) for row in rows]
    row_masks = defaultdict(int)
    degrees = Counter()
    for i, scope in enumerate(scopes):
        for v in scope:
            row_masks[v] |= 1 << i
            degrees[v] += 1
    error_mask = sum(1 << i for i in errors)

    def collisions(mask):
        # Rescore the whole new discrepancy word, independently of the increment formula.
        used = Counter()
        value = 0
        while mask:
            first = mask & -mask
            for v in scopes[first.bit_length()-1]:
                value += used[v]
                used[v] += 1
            mask ^= first
        return value

    for v, mask in row_masks.items():
        assert neighbors[v] == collisions(error_mask ^ mask)
    assert reference == collisions(error_mask ^ ((1 << len(rows))-1))
    assert reference == 438432 and (min(neighbors.values()), max(neighbors.values())) == (120, 511)
    assert sum(comb(d, 2) for d in degrees.values()) == 446592
    return len(row_masks), Counter(neighbors.values())


def auxiliary_start_masses():
    base = ((1, -2, 3), (-1, 4, 5))
    source = NativeCollisionPenalties(base, 2, 1)
    rows = tuple(source.rows())
    nu = source.variables-source.reference
    counts = Counter()
    for t, deco in product((F(1, 2), COLD), (False, True)):
        h, _ = integer_table(thermal_table(deco, t))
        r = F(h[0]*h[2]**3, h[1]**3*h[3])
        by_histogram = {}
        for raw in range(32):
            if all(true_count(row, raw) % 2 == 0 for row in base):
                continue
            denominator = 0
            canonical = source.extend_minimum(raw)
            for j in range(1 << nu):
                word = raw | (j << source.reference)
                hist = Counter(true_count(row, word) for row in rows)
                key = tuple(hist[k] for k in range(4))
                if key not in by_histogram:
                    by_histogram[key] = prod(x**p for x, p in zip(h, key))
                denominator += by_histogram[key]
                if canonical == word:
                    atom = by_histogram[key]
            assert F(denominator, atom) == 8*(1+r**4)**2
            counts['augmented_words'] += 1 << nu
            counts['initial_atoms'] += 1
    return counts


@cache
def delta_histogram(decorated, root, truth, position):
    """Histogram of the actual old loss and loss increment over every native private assignment."""
    anchor, last, blocks = print_native(((1, 2, 3),), decorated)
    masks = literal_masks(blocks[0])
    fixed = sum(bit << i for i, bit in enumerate(truth)) | (root << (anchor-1))
    hist = Counter()
    for tail in range(1 << (last-anchor)):
        full = fixed | (tail << anchor)
        old = loss(masks, full)
        hist[old, loss(masks, full ^ (1 << position))-old] += 1
    return hist


@cache
def delta_weights(decorated, root, truth, position, t):
    hist = delta_histogram(decorated, root, truth, position)
    max_loss = max(d for d, change in hist)
    values = Counter()
    for (d, change), count in hist.items():
        values[change] += count*t.numerator**d*t.denominator**(max_loss-d)
    return values


def expected_physical_flip(rows, augmented, site, decorated, t):
    result = F(0)
    for root in (0, 1):
        before = Counter({0: 1})
        for row in rows:
            names = tuple(map(abs, row))
            if site not in names:
                continue
            truth = tuple((augmented >> (v-1) & 1) ^ (literal < 0)
                          for v, literal in zip(names, row))
            increments = delta_weights(decorated, root, truth, names.index(site), t)
            combined = Counter()
            for old, count in before.items():
                for inc, multiplicity in increments.items():
                    combined[old+inc] += count*multiplicity
            before = combined
        result += sum(w*t**d/(1+t**d) for d, w in before.items())/(2*sum(before.values()))
    return result


def printed_flows():
    base = ((1, -2, 3), (-1, 4, 5))
    source = NativeCollisionPenalties(base, 1, 1)
    rows = tuple(source.rows())
    comparisons = 0
    for deco, t in product((False, True), (F(1, 2), F(3, 4))):
        hs = thermal_table(deco, t)
        for raw, site in ((0, 1), (19, 2), (7, source.reference), (7, source.reference+1)):
            old = source.extend_minimum(raw)
            new = old ^ (1 << (site-1))
            fwd = expected_physical_flip(rows, old, site, deco, t)
            rev = expected_physical_flip(rows, new, site, deco, t)
            ratio = weight(rows, new, hs)/weight(rows, old, hs)
            assert 0 < fwd < min(1, ratio)
            assert fwd == ratio*rev
            # Exact heat bath after averaging private clocks and after integrating all
            # private sites use different transition probabilities on these fixtures.
            assert fwd < ratio/(1+ratio)
            comparisons += 1
    return comparisons


def physical_clock_draws():
    source = NativeCollisionPenalties(((1, -2, 3), (-1, 4, 5)), 1, 1)
    rows = tuple(source.rows())
    rng = Random(27561)
    sites = clocks = 0
    for deco in (False, True):
        incidence = native_clock_rows(source, deco)
        anchor, last, blocks = print_native(rows, deco)
        masks = literal_masks(row for block in blocks for row in block)
        for minimum, ref in product((True, False), (0, 1)):
            word = completed_start(source, 19, deco, rng, reference=ref, minimum=minimum)
            assert set(word) == set(range(1, last+1))
            packed = sum(b << (v-1) for v, b in word.items())
            assert (packed & 31) == 19 and word[source.reference] == ref
            if minimum:
                assert packed % (1 << (anchor-1)) == source.extend_minimum(19, ref)
            for v in list(range(1, anchor+1)) + rng.sample(range(anchor+1, last+1), 17):
                p = clock_probability(incidence, word, v)
                zero = packed & ~(1 << (v-1))
                one = zero | (1 << (v-1))
                delta = loss(masks, one)-loss(masks, zero)
                assert 0 < p < 1 and p/(1-p) == COLD**delta
                bit = rng.randrange(p.denominator) < p.numerator
                word[v] = int(bit)
                packed = one if bit else zero
                clocks += 1
            sites += last
    return sites, clocks


def uniform_exponents():
    for decorated in (False, True):
        prices = TemperaturePrices(COLD, decorated)
        assert prices.r < F(1, 1 << 252) and prices.hs[3]/prices.hs[0] <= 1 << 268
    # Checking the affine coefficient and constant proves the bound for every G >= 1.
    pairs_per_gate = 1792*93//2
    slope = 120*2*252*11 - 3*pairs_per_gate
    assert slope == 415296 and slope - 120*2 - 32*268 - 3 - 9 >= 400000


def joint_control():
    source = NativeCollisionPenalties(((1, 2, 3), (1, 4, 5)), 1, 1)
    # The two sources exchange which of the rows has even literal truth.
    left, right = 1 << 1, 1 << 3
    assert [true_count(row, left) for row in source.base] == [1, 0]
    assert [true_count(row, right) for row in source.base] == [0, 1]
    rng = Random(4907)
    for deco in (False, True):
        word = completed_start(source, left, deco, rng)
        for other in (right, left):
            word = swap_equal_matching_fibers(source, left, right, word, deco, rng)
            assert sum(word[v] << (v-1) for v in range(1, 6)) == other
            assert word[source.reference] == 0
    return 4


if __name__ == "__main__":
    boundary = [literal_boundary(e) for e in (((1,), (-2,)), ((1,), (-1,)))]
    assert boundary[0] == boundary[1]
    warm = auxiliary_start_masses()
    flows = printed_flows()
    sites, clocks = physical_clock_draws()
    swaps = joint_control()
    uniform_exponents()
    print(f"{sum(k for k, counts in boundary)} actual one-site boundaries, range "
          f"{min(boundary[0][1])}..{max(boundary[0][1])}; each opposite reference has 438432 collisions.")
    print(f"{warm['initial_atoms']} exact minimizing-start probabilities from {warm['augmented_words']} "
          f"augmented words, {flows} exact private-averaged physical forward/reverse flows.")
    print(f"Eight full native initializations with {sites} total named bits, {clocks} literal "
          f"heat-bath updates and {swaps} known-fiber swaps; 400000 bits of exit suppression per gate.")
