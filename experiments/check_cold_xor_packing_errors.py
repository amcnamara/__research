"""Every signed defect on a public row packing, including the normalized native count."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from sampling_cold_native_xor_phases import (
    ColdPhases, components_of, greedy_row_packing, printed_packets, set_mask,
)
from signed_pair_summaries_on_affine_sat import clauses_for
from uniform_xor_packet_failures import finite_scopes, image_words, literal_failures


def packed_fixture():
    scopes = finite_scopes()
    n = 15
    image = image_words(scopes, n)
    h = 19109
    public = printed_packets(clauses_for(scopes, 0))
    packing = greedy_row_packing(public.equations)
    assert len(packing) == 4
    all_scopes = [s for s, _ in public.equations]
    assert all_scopes == [set_mask(x-1 for x in s) for s in scopes]
    occupied = 0
    for i in packing:
        assert not occupied & all_scopes[i]
        occupied |= all_scopes[i]
    assert all(m & occupied for m in all_scopes)
    packed_mask = set_mask(packing)
    compared = normalized = draws = 0
    for assignment in range(1 << len(packing)):
        errors = set_mask(j for i, j in enumerate(packing) if assignment >> i & 1)
        charges = image[h] ^ errors
        clauses = clauses_for(scopes, charges)
        rng = Random(1024+assignment)
        rng.shuffle(clauses)
        chart = ColdPhases.from_clauses(clauses, packed_errors=True)
        assert chart.residual == errors
        if errors:
            assert chart.partition_interval(0, F(1, 16)) == (0, 0)
        histogram = Counter()
        for x, syndrome in enumerate(image):
            native = (syndrome ^ charges).bit_count()
            assert chart.native_loss(x) == native
            relative = (x ^ chart.nearest(x)).bit_count()
            assert 3 * (native-errors.bit_count()) >= 8 * relative
            histogram[native] += 1
            compared += 1
        assert min(histogram) == errors.bit_count() and histogram[min(histogram)] == 4
        for eta in (F(1, 2048), F(1, 1 << 256)):
            exact_mean = sum(count * eta**v for v, count in histogram.items()) / (1 << n)
            lower, upper = chart.partition_interval(eta, F(1, 100))
            assert lower/(1 << n) <= exact_mean <= upper/(1 << n)
            assert upper <= F(101, 100)*lower
            normalized += 1
            for _ in range(2):
                word = chart.draw(eta, rng)
                assert chart.native_loss(word) in histogram
                draws += 1
    charged = image[h] ^ packed_mask
    literal_failures(scopes, charged, n)
    chart = ColdPhases.from_clauses(clauses_for(scopes, charged), packed_errors=True)
    ties = 0
    for x, syndrome in enumerate(image):
        centered = x ^ chart.nearest(x)
        energy = sum(chart.exponent(part) for part in components_of(centered, chart.ports))
        assert packed_mask.bit_count() + energy == (syndrome ^ charged).bit_count()
        ties += sum((x ^ g).bit_count() == centered.bit_count() for g in chart.centers) > 1
    return scopes, image, h, packing, compared, normalized, draws, ties


def double_packing(scopes, image, h, packing):
    remaining = [j for j in range(len(scopes)) if j not in packing]
    equations = [(set_mask(v-1 for v in s), 0) for s in scopes]
    second = [remaining[i] for i in greedy_row_packing(equations[j] for j in remaining)]
    erased = tuple(packing) + tuple(second)
    residual = set_mask(erased)
    charges = image[h] ^ residual
    system = printed_packets(clauses_for(scopes, charges))
    chart = ColdPhases(15, system.equations, erased_rows=erased)
    assert chart.soundness_numerator == 2 and chart.residual == residual
    for x, syndrome in enumerate(image):
        centered = (x ^ chart.nearest(x)).bit_count()
        assert 3 * ((syndrome ^ charges).bit_count()-len(erased)) >= 2 * centered
    histogram = Counter((y ^ charges).bit_count() for y in image)
    eta = F(1, 1 << 256)
    z = sum(v*eta**k for k, v in histogram.items())
    lo, hi = chart.partition_interval(eta, F(1, 64))
    assert lo <= z <= hi <= F(65, 64)*lo
    return len(erased), min(histogram)


def reused_conditionals(scopes, image, h, packing):
    signed = image[h] ^ set_mask(packing)
    checked = 0
    for eta in (F(1, 2), F(1, 2048), F(1, 1 << 256)):
        bound = 1 + eta**24 * (1-eta**2)**2 / (1+eta**26)**2
        for j in packing:
            v = scopes[j][0]-1
            for bc in range(1 << 10):
                zero, one = bc << 5, (bc << 5) | (1 << v)
                clean_odd = (image[one]^image[h]).bit_count()-(image[zero]^image[h]).bit_count()
                real_odd = (image[one]^signed).bit_count()-(image[zero]^signed).bit_count()
                assert abs(clean_odd-real_odd) == 2
                d, lam = eta**clean_odd, eta**(real_odd-clean_odd)
                assert 1 + d*(1-lam)**2/(1+lam*d)**2 >= bound
                checked += 1
    return checked


if __name__ == "__main__":
    assert 2**8 * 3**17 * (1-F(2, 3)*F(499, 1000))**64 < 1
    assert F(12, 1000000) < F(1, 24000)
    assert F(57, 100)*20 - F(256, 24) > F(7, 10)
    scopes, image, h, packing, compared, normalized, draws, ties = packed_fixture()
    print(f"{len(packing)} public disjoint rows, {compared} signed native energies, {normalized} normalized partitions, {draws} exact draws, {ties} assigned ties", flush=True)
    print("Degree-two residual size and exact minimum", double_packing(scopes, image, h, packing), flush=True)
    print("Reused clean one-port odds", reused_conditionals(scopes, image, h, packing), flush=True)
