"""Exact Fourier moment comparisons, noisy-basis signatures and two microscopic scores."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

from basis_reliability_for_signed_star_interference import BasisReliability, sparse_native_preimage
from check_flattening_dense_sums_on_repeated_signed_triangles import ring_of_triangles
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def compare_moments(rng):
    comparisons = 0
    for d in (5, 7, 9):
        n = d-1
        rows = [1 << i for i in range(n)] + [(1 << n)-1]
        h = rng.randrange(1 << d)
        signs = [(-1)**((h >> i) & 1) for i in range(d)]
        m = [sum(s*(-1)**parity(row & x) for row, s in zip(rows, signs, strict=True))
             for x in range(1 << n)]
        for radius in range((d-1)//2):
            center = rng.randrange(1 << n)
            addresses = [center ^ row_sum(rows, e) for e in range(1 << d)
                         if e.bit_count() <= radius]
            assert len(set(addresses)) == len(addresses)
            for _ in range(2):
                c = [0]*(1 << n)
                for a in addresses:
                    c[a] = rng.randint(-4, 4)
                base = sum(v*v for v in c)
                values = [sum(c[a]*(-1)**parity(a & x) for a in addresses) for x in range(1 << n)]
                for k in range(1, (d-1)//2-radius+1):
                    c = [sum(s*c[y ^ row] for s, row in zip(signs, rows, strict=True))
                         for y in range(1 << n)]
                    moment = sum(v*v*spin**(2*k) for v, spin in zip(values, m, strict=True))
                    assert moment == (1 << n)*sum(a*a for a in c)
                    assert sum(a*a for a in c) <= (4*d*(radius+k))**k*base
                    comparisons += 1
        # At the last unique radius every address occurs, so the target is exactly writable.
        boundary = [row_sum(rows, e) for e in range(1 << d) if 2*e.bit_count() < d]
        assert len(set(boundary)) == len(boundary) == 1 << n
        chosen = rng.randrange(1 << n)
        assert all(sum((-1)**parity(a & (x ^ chosen)) for a in boundary)
                   == (1 << n)*int(x == chosen) for x in range(1 << n))
    return comparisons


def basis_identities(rng):
    checked = 0
    for n in range(1, 7):
        for _ in range(12):
            rows = [rng.randrange(1 << n) for _ in range(n+5)]
            target = rng.randrange(1 << len(rows))
            signs = BasisReliability(rows, target, n)
            r = len(signs.basis)
            for i, mask in enumerate(signs.supports):
                assert row_sum(signs.basis, mask) == rows[i]
            for z in (F(0), F(1, 5), F(3, 4), F(1)):
                p = (1-z)/2
                signed = 0
                erased = 0
                for which in range(1 << r):
                    k = which.bit_count()
                    score = sum(s*(-1)**parity(which & a)
                                for s, a in zip(signs.signs, signs.supports, strict=True))
                    signed += score*p**k*(1-p)**(r-k)
                    forced = sum(s for s, a in zip(signs.signs, signs.supports, strict=True)
                                 if not a & ~which)
                    erased += forced*z**k*(1-z)**(r-k)
                assert signed == erased == signs.score_polynomial(z)
                high, score = signs.deterministic_word(z)
                y = sum(parity(row & high) << i for i, row in enumerate(rows))
                assert score == len(rows)-2*(y ^ target).bit_count() and score >= signed
                checked += 1
    for length in (3, 5, 7):
        r = length-1
        rows = [1 << i for i in range(2*r)] + [(1 << r)-1, ((1 << r)-1) << r]
        signed = BasisReliability(rows, rng.getrandbits(len(rows)), 2*r, range(len(rows)))
        held = range(2*r, 2*r+2)
        for j in (1, 2):
            for subset in combinations(held, j):
                a = 0
                for i in subset:
                    a ^= signed.supports[i]
                assert a.bit_count()+j >= length
    return checked


def actual_constants():
    h = F(27065987806868645, 288230376151711744)
    mean = 30*(h-F(3, 32))
    assert mean > F(45, 10000)
    assert 2*((mean-F(1, 1000))/60)**2 > F(1, 200000000)
    assert F(2*107, 112) + F(2, 400) < F(23, 12)
    assert F(500000).numerator**59522 > 2**1000000
    assert F(40000*10001, 10**10) < F(41, 1000)
    assert F(28135, 10000)/(1-F(1, 59522)-F(1, 10000)) < F(2814, 1000)
    assert 1-F(2814, 2815) == F(1, 2815)
    return mean, F(1, 200000000)


def packed_marginal():
    cycles = [list(range(7)), [0, *range(7, 15)]]
    rows, held, sites = [], [], []
    for cycle in cycles:
        middle = len(cycle)//2
        for j, v in enumerate(cycle):
            w = cycle[(j+1) % len(cycle)]
            if j == middle:
                held.append(len(rows))
                sites.extend((v, w))
            rows.append((1 << v) | (1 << w))
    basis = [row for i, row in enumerate(rows) if i not in held]
    z = F(1, 3)
    short = min(k.bit_count() for k in range(1, 1 << len(basis))
                if not row_sum(basis, k) & ~sum(1 << v for v in sites))
    hist = [0]*16
    for x in range(1 << 15):
        observed = sum(((x >> v) & 1) << j for j, v in enumerate(sites))
        hist[observed] += 2**sum(not parity(row & x) for row in basis)
    total = sum(hist)
    tv = sum(abs(F(n, total)-F(1, 16)) for n in hist)/2
    assert short == 6
    assert 4*tv**2 <= 15*z**(2*short)
    return short, tv


def mounted(rng, decorated):
    cells = 3
    repetitions = (2, 4, 10)
    packets = print_native(ring_of_triangles(cells, repetitions), decorated)[2]
    hidden, _ = transformed([row for packet in packets for row in packet], rng)
    source, kind, mapping = recover_printed_junctions(hidden)
    checks = SignedFourChecks(source)
    names = {v:i for i, v in enumerate(checks.sites)}
    matrix = [sum(1 << names[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    target = odd_target(checks.model.rows, checks.pivots)
    reader = BasisReliability(matrix, target, len(names))
    assert len(reader.basis) == 2*cells
    assert reader.counts == Counter({1:6*cells, 2:-10*cells})
    z = reader.tune()
    assert z == F(3, 10)
    expectation = (1+reader.score_polynomial(z)/len(matrix))/2
    assert expectation == F(169, 320)
    assert (1+reader.score_polynomial(F(1))/len(matrix))/2 == F(3, 8)
    high, score = reader.deterministic_word(z)
    native, raw, changes = sparse_native_preimage(checks, matrix, high)
    assert changes <= 2*cells and native <= 28*cells and 32*native < 90*len(matrix)
    _physical_word(hidden, source, kind, mapping, raw, native)
    colors = {v:1+2*(1 ^ raw[v]) for v in checks.sites}
    actual = sum(t == 2 for t in checks.profile(colors).values())
    assert 2*actual-len(matrix) == score
    return len(hidden), (z, expectation), (actual, len(matrix)), changes, native


if __name__ == "__main__":
    rng = Random(241903)
    print("Exact Fourier high moments and last-radius controls", compare_moments(rng), flush=True)
    print("Noisy, erased and rounded row-basis identities", basis_identities(rng), flush=True)
    print("Native loss margin per pivot and certified uniform exponent per name", actual_constants(), flush=True)
    print("Packed held-out site marginal, first supported character length and TV", packed_marginal(), flush=True)
    for decorated in (False, True):
        print("Hidden printer, tuned reliability, parity score, site changes and native loss",
              mounted(rng, decorated), flush=True)
