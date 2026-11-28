"""Compare complete shell transforms, exact leaf readouts and a 120-row opposite-promise control."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from fourier_leaf_measurement_for_warm_loss import (
    balance_probability, core_parity_on_balance, full_record_law, leaf_weight_law, private_leaf_mask,
)
from interference_under_a_left_syndrome_budget import krawtchouk
from quantum_access_to_warm_loss_records import row_images
from uniform_xor_packet_failures import finite_scopes, image_words


def from_row_subsets(n, rows, sign, eta):
    # The character carried by a row subset is the XOR of its public row directions.
    boundary = [0]
    for row in rows:
        word = sum(1 << j for j in row)
        boundary.extend([w ^ word for w in boundary])
    r = len(rows)
    # At h=0 the unsigned shell amplitude counts the classical words of that loss.
    norm = F(0)
    shells = []
    for loss in range(r+1):
        radial = [krawtchouk(r, loss, size) for size in range(r+1)]
        transform = Counter()
        for a, h in enumerate(boundary):
            transform[h] += (-1)**((a & sign).bit_count() % 2)*radial[a.bit_count()]
        scale = F(1 << n, 1 << r)
        counts = {h: scale*v for h, v in transform.items() if v}
        assert all(q.denominator == 1 for q in counts.values())
        norm += eta**loss*counts.get(0, 0)
        shells.append(counts)
    return {(v, h): eta**v*s*s/(norm*(1 << n)) for v, data in enumerate(shells) for h, s in data.items()}


def small_records():
    core = tuple(product(range(2), range(2, 4), range(4, 6)))
    rows = core+((0, 6, 7), (4, 8, 9))
    assert private_leaf_mask(rows) == private_leaf_mask(reversed(rows)) == (1 << 6) | (1 << 8)
    image = row_images(10, rows)
    core_image = row_images(6, core)
    eta = F(7, 8)
    spectra = entries = marginal_bins = translations = 0
    for sign in (0, 1, 7, 51, 105, 545, 908):
        law = full_record_law(image, sign, eta)
        assert sum(law.values()) == 1 and law == from_row_subsets(10, rows, sign, eta)
        spectra += 1
        entries += len(law)
        for shift in (13, 514):
            assert full_record_law(image, sign ^ image[shift], eta) == law
            translations += 1
        hist = Counter((y ^ (sign & 255)).bit_count() for y in core_image)
        parity = (sign & 255).bit_count() % 2
        for size in range(3):
            for leaves in combinations((7, 9), size):
                mask = sum(1 << j for j in leaves)
                traced = Counter()
                for (v, h), prob in law.items():
                    assert (h >> 6 & 1) == (h >> 7 & 1) and (h >> 8 & 1) == (h >> 9 & 1)
                    traced[v, (h & mask).bit_count()] += prob
                assert traced == leaf_weight_law(hist, 2, size, eta)
                marginal_bins += len(traced)
        mask = (1 << 7) | (1 << 9)
        revealed = Counter()
        for (v, h), prob in law.items():
            output = core_parity_on_balance(v, h, mask)
            assert output == core_parity_on_balance(v, h, private_leaf_mask(rows))
            if output is not None:
                revealed[output] += prob
        assert revealed == {parity: balance_probability(2, eta)}
    return spectra, entries, marginal_bins, translations


def balanced_shells():
    shell_tests = 0
    for size in (2, 4, 6, 8, 12, 16, 32, 64, 128, 256):
        half = size//2
        for ell in range(size+1):
            want = 0 if ell % 2 else (-1)**(ell//2)*comb(half, ell//2)
            assert krawtchouk(size, ell, half) == want
            shell_tests += 1
        for eta in (F(1, 8), F(7, 8), F(1)):
            chance = balance_probability(size, eta)
            direct = sum(eta**ell*krawtchouk(size, ell, half)**2 for ell in range(size+1))
            assert chance == F(comb(size, half), 1 << size)*direct/(1+eta)**size
            assert chance >= F(3, 16*size)
    return shell_tests, 30


def regular_fixture():
    image = image_words(finite_scopes(), 15)
    eta = F(7, 8)
    even = 0x5C14312C5CABFC07EB76709163CC97
    checks = []
    for sign, minimum in ((0, 0), (even, 40), (even ^ 1, 41)):
        hist = Counter((w ^ sign).bit_count() for w in image)
        assert min(hist) == minimum and all((v ^ sign.bit_count()) % 2 == 0 for v in hist)
        # Seven attached rows are the original floor(120/16). Measuring six leaves leaves one warm failure.
        for leaves, observed in ((7, 0), (7, 2), (7, 4), (7, 6), (8, 8)):
            law = leaf_weight_law(hist, leaves, observed, eta)
            kept = {item: mass for item, mass in law.items() if item[1] == observed//2}
            chance = sum(kept.values())
            assert chance == (balance_probability(observed, eta) if observed else 1)
            bias = sum((-1)**v*p for (v, _), p in kept.items())/chance
            assert bias == (-1)**sign.bit_count()*F(1, 15)**(leaves-observed)
            checks.append((minimum, leaves, observed, bias))
    return len(checks), [x[-1] for x in checks if x[1:3] == (7, 6)]


if __name__ == "__main__":
    print("Full rational spectra, nonzero (v,h) entries, traced bins and translations", small_records(), flush=True)
    print("Central shell coefficients and normalized herald probabilities", balanced_shells(), flush=True)
    print("Regular literal loss controls and conditional six-leaf biases", regular_fixture(), flush=True)
