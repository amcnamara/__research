"""Check the dual-code price and read two complete numbered files without supplied sign generators."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_double_star_couplings_at_the_original_sat_verifier import add_star, fixed_stars
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from short_sign_inventory_for_uniform_sat_parity_marginals import (
    certified_prices, dual_histogram, mean_absolute_coefficients, packed_code_words,
    span, systematic_generators,
)

EXPECTED_HASH = (
    "87fb1f2da05dc83b95ba95276b53b0847a4abb4bf4b6eb9fa567cda8a88e7835",
    "094591cb214d0579a08aa42a4bce435f3f15a0ca117c55608e8a48f43801fc28",
)


def small_coefficients():
    h = 3
    n = 2*h
    bank = (1 << h) - 1
    words = range(1 << n)
    costs = {x: [min((x & y & bank).bit_count(), ((x & y) >> h).bit_count()) for y in words]
             for x in words}
    weights = mean_absolute_coefficients(h)
    for mask in words:
        for p in (0, 1):
            summed = sum(abs(sum(((-1)**((mask & y).bit_count())) * costs[x][y] for y in words))
                         for x in words if x.bit_count() % 2 == p)
            assert weights[p][(mask & bank).bit_count(), (mask >> h).bit_count()] == summed
    trials = 0
    for a, b in combinations((1, 2, 3, 8, 15, 32, 45, 63), 2):
        inventory = tuple(span((a, b)))
        prices = certified_prices(h, weights, dual_histogram(h, (a, b)))
        for p in (0, 1):
            exact = sum(min(sum(costs[x][s ^ y] for s in inventory) for y in words)
                        for x in words if x.bit_count() % 2 == p)
            assert prices[p] <= Fraction(exact, 2**(n-1) * len(inventory))
            trials += 1
    print("direct absolute Walsh coefficients, independent exact conditional minima", 2*len(words), trials)


def physical(rank, seed, folder):
    width = 15
    generator = systematic_generators(30, rank, seed)
    prices = certified_prices(width, mean_absolute_coefficients(width), dual_histogram(width, generator))
    count = 1 << rank
    assert count * min(prices) > Fraction(45*(count+4), 16)
    left = [i % 5 in (0, 2) for i in range(30)]
    right_frame = sum((i % 7 in (0, 3, 6)) << i for i in range(30))
    stars = []
    for word in span(generator):
        add_star(stars, 3, 4, range(30), left, [(word ^ right_frame) >> i & 1 for i in range(30)])
    add_star(stars, 1, 3, range(30), [1]*30, left)
    fixed_stars(stars, (0, 0, 0))
    ordinary = ordinary_rows(stars)
    incoming = dict.fromkeys(range(1, 151), 0)
    for i, bit in enumerate(left):
        incoming[91+i] = int(bit)
        incoming[121+i] = i % 3 == 1
    receipts = []
    for decorated in (False, True):
        path = folder / "received.i32"
        digest = write_native(path, ordinary, decorated)
        assert digest == EXPECTED_HASH[decorated]
        native, dim, found, p, (start, direct), scores = packed_code_words(path, incoming)
        assert native.decorated == decorated and dim == rank and p == 0 and found == prices
        assert scores[1] == 0 and scores[0] > Fraction(45*(count+4), 16)
        for name in range(1, 151):
            assert start[name] == incoming[name]
        assert all(direct[name] == incoming[name] for name in range(1, 91))
        for group in range(5):
            assert sum(direct[i] ^ incoming[i] for i in range(30*group+1, 30*group+31)) % 2 == 0
        receipts.append(scores)
        print("signed file, rank, seed, format, SHA256, pivots, clauses, exact lower prices, scores",
              rank, seed, decorated, digest, count+4, len(native.rows), found, scores, flush=True)
        del native
        path.unlink()
    assert receipts[0] == receipts[1]


if __name__ == "__main__":
    small_coefficients()
    with TemporaryDirectory() as folder:
        physical(14, 14, Path(folder))
