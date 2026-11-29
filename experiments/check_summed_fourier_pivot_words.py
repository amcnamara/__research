"""Exhaustive spectra, affine prices and actual frustrated 15+15 words."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, log, sqrt
from random import Random

from check_one_sided_pivot_costs import parity_packets
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_switching_the_total_loss_of_pivot_tables import corner_packet
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from fourier_coordinates_of_the_summed_pivot_loss import (
    bank_options, bits, character, coordinates, decode_spectrum, native_fourier_word,
    paired_bank_word, spectral_word, summed_spectrum,
)
from minimizing_planar_fano_bands import Factor
from small_components_of_the_balanced_exterior import ExteriorComponents
from switching_the_total_loss_of_pivot_tables import local_tables


def spectrum_controls():
    rng = Random(625)
    scores = fibers = repairs = 0
    for n in range(1, 9):
        names = tuple(range(80, 80 + n))
        for _ in range(8):
            tables = []
            for _ in range(2 * n):
                sites = tuple(rng.sample(names, rng.randint(1, min(n, 5))))
                tables.append(Factor(sites, {b: rng.randrange(6)
                                            for b in product((0, 1), repeat=len(sites))}))
            spectrum = summed_spectrum(tables, names)
            values = []
            for x in range(1 << n):
                word = {p: x >> i & 1 for i, p in enumerate(names)}
                val = sum(f.value(word) for f in tables)
                assert val == sum(a * character(row, x) for row, a in spectrum.items())
                values.append(val)
                scores += 1
            exact = decode_spectrum(spectrum, n)
            assert exact.loss == min(values) == values[exact.word]
            rows = [r for r in spectrum if r]
            for k in (0, 1, min(4, len(rows))):
                keep = rng.sample(rows, min(k, len(rows)))
                out = decode_spectrum(spectrum, n, keep)
                groups = {}
                for i, val in enumerate(values):
                    key = tuple(character(r, i) for r in keep)
                    groups.setdefault(key, []).append(val)
                assert out.slice_mean == min(Q(sum(g), len(g)) for g in groups.values())
                assert min(values) <= values[out.word] == out.loss <= out.slice_mean
                assert out.slice_mean - min(values) <= out.tail_weight
                fibers += len(groups)
        for _ in range(40):
            forms = [1 << i for i in range(n)]
            forms += rng.sample([i for i in range(1, 1 << n) if i.bit_count() > 1],
                                min(n, (1 << n) - n - 1))
            coeff = {r: rng.choice((-1, 1)) * Q(rng.randint(1, 20), 8) for r in forms}
            answer = decode_spectrum(coeff, n)
            assert answer.loss == min(sum(a * character(r, x) for r, a in coeff.items())
                                      for x in range(1 << n))
            repairs += 1
    return scores, fibers, repairs


def literal_spectra():
    rows = parity_packets(3)
    model = ExteriorComponents(rows)
    names = sorted(model.pivots)
    tables = local_tables(model, 7)
    spectrum = summed_spectrum(tables.values(), names)
    separate = sum(abs(a) for f in tables.values()
                   for r, a in summed_spectrum([f], names).items() if r)
    assert separate == Q(63, 2)
    assert sum(abs(a) for r, a in spectrum.items() if r) == spectrum[0] == Q(9, 2)
    cost, word, result = spectral_word(rows, 7, 9)
    assert cost == literal_score(rows, word) == 0 and result.signed_lower == 0
    return len(tables), separate, result.uniform_mean


def affine_controls():
    rng = Random(674)
    floors = cosets = 0
    for n in range(3, 9):
        names = tuple(range(1, n + 1))
        for _ in range(12):
            # Complement the local activation coordinates in half the tables of
            # each pivot. Independently vary the critical sets in both tables.
            factors = []
            for i in range(n):
                sites = (i, (i + 1) % n, (i + 2) % n)
                polarity = rng.randrange(8)
                for flip in (0, 7):
                    critical = [rng.randrange(1, 8) for _ in range(4)]
                    costs = {}
                    for b in product((0, 1), repeat=3):
                        active = sum(bit << j for j, bit in enumerate(b)) ^ polarity ^ flip
                        costs[b] = min((active & d).bit_count() for d in critical)
                    factors.append(Factor(tuple(v + 1 for v in sites), costs))
            spectrum = summed_spectrum(factors, names)
            rank = rng.randrange(min(4, n) + 1)
            checks, _ = coordinates(rng.sample(range(1, 1 << n), rank))
            span = {0}
            for row in checks:
                span |= {x ^ row for x in span}
            total_rank = 0
            for f in factors:
                support = sum(1 << (p - 1) for p in f.sites)
                local_size = sum(not (x & ~support) for x in span)
                total_rank += local_size.bit_length() - 1
            grouped = {}
            for x in range(1 << n):
                val = sum(a * character(row, x) for row, a in spectrum.items())
                grouped.setdefault(tuple(character(row, x) for row in checks), []).append(val)
            for costs in grouped.values():
                mean = Q(sum(costs), len(costs))
                assert abs(mean - spectrum.get(0, 0)) <= Q(total_rank, 4)
                cosets += 1
            floors += len(factors)
    return floors, cosets


def forest_moments():
    # Two opposed implication cycles meet at site 0. Setting each row's
    # pivot for odd literal parity gives a local zero-cost law.
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
    signs = [(1, 0), (1, 0), (1, 1), (0, 0), (1, 0), (1, 0)]
    costs, odd = {}, []
    for ext in range(32):
        price = mismatch = 0
        for j, ((u, v), (a, b)) in enumerate(zip(edges, signs)):
            x, y = ((ext >> u) & 1) ^ a, ((ext >> v) & 1) ^ b
            if not x and not y:
                price |= 1 << j
            mismatch |= (1 ^ x ^ y) << j
        odd.append(mismatch)
        for pins in range(64):
            val = (price & ~pins).bit_count()
            costs[pins] = min(costs.get(pins, 7), val)
    table = Factor(tuple(range(6)), {tuple((z >> i) & 1 for i in range(6)): cost
                                    for z, cost in costs.items()})
    spectrum = summed_spectrum([table], range(6))
    assert all(costs[z] == 0 for z in odd) and spectrum[0] > 0
    for r in range(1, 64):
        observed = sum(character(r, z) for z in odd)
        degree = Counter(v for i in bits(r) for v in edges[i])
        assert bool(observed) == all(d % 2 == 0 for d in degree.values())
        if r.bit_count() < 3:
            assert observed == 0
    return spectrum[0], len(odd) * 63


def noise_profile_controls():
    rng = Random(209)
    direct = antipodes = 0
    for n in range(2, 9):
        names = tuple(range(n))
        values = {b: rng.randrange(81) for b in product((0, 1), repeat=n)}
        z = rng.randrange(1 << n)
        chosen = tuple(z >> i & 1 for i in names)
        values[chosen] = 0
        coeff = summed_spectrum([Factor(names, values)], names)
        height = max(values.values())
        even = sum(abs(a) for row, a in coeff.items() if row and row.bit_count() % 2 == 0)
        observed = {}
        for t in (Q(-1), Q(-2, 3), Q(-1, 48), Q(0), Q(1, 48), Q(2, 3), Q(1)):
            following = (1 - t) / 2
            raw = Q(0)
            for b, val in values.items():
                distance = sum(x != y for x, y in zip(chosen, b))
                raw += (height - val) * following**distance * (1-following)**(n-distance)
                direct += 1
            polynomial = height - sum(a * character(row, z) * t**row.bit_count()
                                      for row, a in coeff.items())
            assert raw == polynomial >= 0
            observed[t] = raw
        for t in (Q(1, 48), Q(2, 3), Q(1)):
            assert observed[t] + observed[-t] <= 2*observed[0] + 2*t*t*even
            antipodes += 1
    # Rational enclosure from ln(2) = 2 atanh(1/3).
    log_upper = 2 * sum(Q(1, (2*j+1)*3**(2*j+1)) for j in range(10)) + Q(9, 4*21*3**21)
    eta, t, h = Q(1, 2**25), Q(1, 48), Q(1, 8)
    b = Q(6430341, 10**10)
    assert (b - 9*eta)**2 > 20*eta*log_upper and b > 9*eta
    norm_floor = (h*t - 9*eta*(1-t) - 2*b) / (2*t*t)
    assert norm_floor > Q(151814, 100000) and norm_floor - h > Q(139314, 100000)
    return direct, antipodes, norm_floor


def central_layers():
    # Constants in the optional per-cell lower bound from a signed second difference.
    checks = 0
    for n in (3, 5, 7, 9, 11):
        q = n // 2
        shell = {tuple(x >> i & 1 for i in range(n)): int(x.bit_count() == q)
                 for x in range(1 << n)}
        coeff = summed_spectrum([Factor(tuple(range(n)), shell)], range(n))
        even = sum(abs(a) for row, a in coeff.items() if row.bit_count() % 2 == 0)
        assert even == Q(comb(n, q), 2**(q + 1))
        checks += 1 << n
    assert Q(11 * comb(21, 10), 4096) == Q(969969, 1024)
    return checks


def cell_formula(side, d, frustrated):
    if side < 2 or d < 4 or d % 4:
        raise ValueError("a torus of side at least two and a positive multiple of four are required")
    cells, size = side * side, 4 * d
    fresh = cells * size + 1
    rows = []
    for cell in range(cells):
        root = cell * size + 1
        for layer in range(15):
            template = 0 if not frustrated or layer < 13 else layer - 12
            for reverse in (0, 1):
                a, b = fresh, fresh + 1
                fresh += 2
                for j in range(size):
                    if j == 0 and layer < 12:
                        continue
                    group, index = divmod(j, d)
                    switched = ((template & index).bit_count() & 1) ^ reverse
                    p = (root + j) * (-1 if switched else 1)
                    rows.append((p, a * (-1 if group & 1 else 1),
                                  b * (-1 if group & 2 else 1)))
    for i, j in product(range(side), repeat=2):
        sites = (size * (i * side + j) + 1, size * (((i + 1) % side) * side + j) + 1,
                 size * (i * side + (j + 1) % side) + 1)
        rhs = (i + 2 * j) % 3 == 0
        for corner in product((0, 1), repeat=3):
            if bool(sum(corner) % 2) != rhs:
                rows.extend(corner_packet(sites, corner, fresh))
                fresh += 4
    return pad(rows, range(1, cells * size + 1), fresh)


def fair_price(d):
    return sum(Q(sum(comb(d, k) for k in range(t, d + 1)), 2 ** d) ** 4
               for t in range(1, d + 1))


def dense_controls():
    rng = Random(269)
    records = []
    for side, d, frustrated in ((2, 4, False), (2, 4, True), (2, 24, True),
                                (4, 24, False), (4, 24, True)):
        rows = cell_formula(side, d, frustrated)
        received, _ = transformed(rows, rng)
        cost, word, lower, flips = paired_bank_word(received)
        assert all(r == 1 and t == 0 for r, t in flips.blocks)
        assert len(flips.blocks) == side * side
        assert cost == lower == literal_score(received, word) == (d - 1) * frustrated * side**2
        native = []
        if side == 2 and d == 24:
            for decorated in (False, True):
                printed = [r for part in print_native(rows, decorated)[2] for r in part]
                shuffled, _ = transformed(printed, rng)
                val, full, cert = native_fourier_word(shuffled, paired_bank_word)
                assert literal_score(shuffled, full) == cert[0] == val == cost
                native.append(len(shuffled))
        records.append((side, d, frustrated, len(rows), cost, native))
    # A complete finite spectrum, including all even interactions of the banks.
    # A single complementary pair on four pivots per group keeps this test small.
    rows = cell_formula(2, 4, True)
    model = ExteriorComponents(rows)
    component = next(c for c in model.sites if len(model.by_component[c]) == 16)
    bank = bank_options(model, component)
    groups = [sum(1 << (abs(p) - 1) for p in option) for option in bank]
    signs = sum(1 << (abs(p) - 1) for option in bank for p in option if p < 0)
    sites = sorted(p for group in groups for p in bits(group))
    vals = {}
    for b in product((0, 1), repeat=16):
        x = sum(bit << p for p, bit in zip(sites, b)) ^ signs
        ones = [(x & group).bit_count() for group in groups]
        vals[b] = 4 + min(ones) - max(ones)
    spec = summed_spectrum([Factor(tuple(sites), vals)], sites)
    assert all(r.bit_count() % 2 == 0 for r in spec)
    assert any(r.bit_count() > 2 for r in spec)
    assert spec[0] < sum(abs(a) for r, a in spec.items() if r)
    return records, len(spec), max(r.bit_count() for r in spec)


if __name__ == "__main__":
    print("summed values, affine fiber means, weighted repairs", spectrum_controls(), flush=True)
    print("literal torus packets, separate norm, exact mean", literal_spectra(), flush=True)
    print("balanced local tables and projected affine means", affine_controls(), flush=True)
    print("odd-completion mean comparison and signed character tests", forest_moments(), flush=True)
    print("direct noise averages, antipodal tests, certified even norm", noise_profile_controls(),
          flush=True)
    print("central-layer character controls", central_layers(), flush=True)
    d = 24
    bulk_floor = (30 * fair_price(d) - 12) / (120 * d)
    assert bulk_floor > Q(3, 32)
    hard_mean = 1/8 - 9 * 2**-25 - sqrt(20 * 2**-25 * log(2))
    assert hard_mean - 15/500 > 3/32
    print("fair bank floor after all anchor equations, hard rank floor",
          float(bulk_floor), hard_mean - 15/500, flush=True)
    print("scrambled native cells, even Walsh support count and degree", dense_controls())
