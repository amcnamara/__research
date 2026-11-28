"""Verify native counts and every unranked word on small actual formula fibers."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_native_loss_components import cycle_histogram, scrambled, seven, two_bit_cells
from check_residual_loss_after_xor_extraction import assignment
from residual_loss_after_xor_extraction import extract_packets, walsh_eighths
from sampling_separable_native_loss import split_characters
from signed_pair_summaries_on_affine_sat import clauses_for
from trellis_for_residual_native_loss import NativeLossTrellis


def small_checks(rng):
    fixtures = [[], [(3, -7, 27)], seven((1, 2, 3)), two_bit_cells(3, True)]
    signs = [tuple(j*s for j, s in zip((1, 2, 3), row)) for row in product((-1, 1), repeat=3)]
    fixtures.append([row for row in signs if row[0] == 1])
    for _ in range(35):
        rows = clauses_for([(1, 2, 3)], rng.randrange(2))
        for _ in range(rng.randrange(1, 10)):
            row = tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, 7), 3))
            rows.extend([row]*rng.randrange(1, 3))
        fixtures.append(rows)
    ranked = histograms = 0
    for rows in fixtures:
        system = extract_packets(rows)
        dim, forms = system.coordinates()
        costs = {tuple(assignment(forms, x).values()): direct_loss(rows, assignment(forms, x))
                 for x in range(1 << dim)}
        length = len([m for m in walsh_eighths(system.residual, forms) if m])
        for order in (None, rng.sample(range(length), length)):
            model = NativeLossTrellis(system, order)
            assert tuple(len(layer) for layer in model.suffix) == tuple(1 << w for w in model.widths)
            assert model.by_loss == Counter(costs.values())
            histograms += 1
            for cutoff in {0, 1, Fraction(len(rows), 16), len(rows)+1}:
                expected = {word for word, cost in costs.items() if cost < cutoff}
                count = model.count_below(cutoff)
                assert count == len(expected)
                actual = {tuple(model.unrank_below(cutoff, i).values()) for i in range(count)}
                assert actual == expected
                ranked += count
                if not count:
                    try:
                        model.draw_below(cutoff, rng)
                    except ValueError:
                        pass
                    else:
                        raise AssertionError("empty verified set")
    return histograms, ranked


def connected_checks(rng):
    draws = 0
    for n in (3, 5, 17, 64, 128):
        canonical = two_bit_cells(n, degree_eight=True)
        expected = cycle_histogram(n)
        for rows in (canonical, scrambled(canonical, rng)):
            system = extract_packets(rows)
            dim, forms = system.coordinates()
            spectrum = walsh_eighths(system.residual, forms)
            assert dim == 2*n and len(spectrum) == 5*n+1
            assert [len(basis) for basis, _ in split_characters(spectrum)] == [2*n]
            model = NativeLossTrellis(system, width_limit=6)
            assert max(model.widths) <= 4 and model.by_loss == expected
            count = model.count_below(Fraction(n, 2))
            p = Fraction(count, 4**n)
            assert 0 < p and p*p <= Fraction(3, 4)**n
            for _ in range(6):
                word = model.draw_below(Fraction(n, 2), rng)
                assert direct_loss(rows, word) < Fraction(n, 2)
                draws += 1
        print(f"{n} cycle cells, rank {dim}, width {max(model.widths)}, strict probability {float(p):.12g}")
    return draws


if __name__ == "__main__":
    rng = Random(200724)
    histograms, ranked = small_checks(rng)
    print(f"{histograms} literal histograms and {ranked:,} exhaustively unranked native words")
    print(f"{connected_checks(rng)} uniform passing draws from canonical and scrambled cycles")
