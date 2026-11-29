"""Exact collective-kernel laws, finite population margins and two hidden physical printers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, exp, log
from random import Random

from canceling_unobserved_star_components_in_activity_polynomials import compress, indices
from check_flattening_dense_sums_on_repeated_signed_triangles import ring_of_triangles
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import (
    collective_step, native_opposite_word, near_square_sample, selected_solution,
    shortened_basis, tolerant_component_word,
)
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def exact_laws(rng):
    checks = 0
    for n in range(2, 8):
        variables = 3
        rows = [rng.randrange(8) for _ in range(n)]
        h = rng.randrange(1 << n)
        u = F(2, 5)
        w = (1-u)/(1+u)
        kernel = [d for d in range(1 << n) if not row_sum(rows, d)]
        total = sum(u**d.bit_count() for d in kernel)
        flow = defaultdict(F)
        first_hits = support_hits = F()
        outputs = [sum(parity(row & x) << i for i, row in enumerate(rows))
                   for x in range(1 << variables)]
        for s in range(1 << n):
            k = s.bit_count()
            basis = shortened_basis(rows, s)
            words = [row_sum(basis, a) for a in range(1 << len(basis))]
            assert sorted(words) == [d for d in kernel if not d & ~s]
            fits = selected_solution(rows, h, s, variables) is not None
            assert fits == any(not (y ^ h) & s for y in outputs)
            assert sum((-1)**parity(h & d) for d in words) == fits*len(words)
            base = u**k*(1-u)**(n-k)
            first_hits += base*fits
            support_hits += base*len(words)*fits/total
            for d in words:
                for other in words:
                    flow[d, other] += base/(total*len(words))
        for d in kernel:
            assert sum(flow[d, other] for other in kernel) == u**d.bit_count()/total
            assert all(flow[d, other] == flow[other, d] for other in kernel)
            s, other = collective_step(rows, d, u, rng)
            assert not d & ~s and not other & ~s and not row_sum(rows, other)
        assert support_hits == sum(w**(y ^ h).bit_count() for y in outputs)/sum(
            w**y.bit_count() for y in outputs)
        assert first_hits >= (1-u)**min((h ^ y).bit_count() for y in outputs)
        exact = min((h ^ y).bit_count() for y in outputs)
        assert tolerant_component_word(rows, h, variables, variables)[0] == exact
        checks += 1 << n
    return checks


def constants():
    n, p, u = 1, 59522, F(1, 32768)
    assert u*p > F(9, 5)*n and F(131071, 8589803521)*p < n
    assert F(4965, 10000)*u - F(7, 10*p) > F(1, 300000)
    assert F(49, 100)*u - F(7, 10*p) > F(1, 320000)
    assert F(4965, 10000) - F(7, 10)/(p*2*u) > F(3, 10)
    # Integer certificate that the union exponent exceeds .003 per exterior name.
    numerator = (100*3999)**3999
    denominator = (51*4000)**3999*4000
    assert numerator**26*997**100000 > denominator**26*2000**100000
    assert 60*F(271829, 100000)**63 < F(2**128, 10**9)
    assert F(2_000_000*30, 2**50) < F(1, 10**7)
    assert 3*30*F(1, 2**50) > F(1, 2**48)
    a = 1/4000
    exponent = 26/25*((1-a)*log(100/51) + a*log(a) + (1-a)*log(1-a)) - log(2)
    return exponent, 60*exp(63)*2**-128


def near_square_finite(rng):
    n = 130
    rows = [(1 << 0) | (1 << (1+i%129)) for i in range(140)] + [2]*3
    chosen, kept = near_square_sample(rows, n, rng)
    assert len(chosen) == (26*n+24)//25 and all(rows[i] == 2 for i in kept)
    for population in range(3, 13):
        for correct in range(1, population):
            for m in range(1, population+1):
                allowed = min(m, 2)
                count = sum(comb(population-correct, e)*comb(correct, m-e)
                            for e in range(allowed+1))
                bound = comb(m, allowed)*F(correct, population)**(m-allowed)
                assert F(count, comb(population, m)) <= bound


def diluted_ring(cells, repeats, charged):
    if repeats < 4 or repeats % 2 or not set(charged) <= set(range(cells)):
        raise ValueError("an even replication count at least four and valid charged cells are required")
    rows = ring_of_triangles(cells, (repeats,)*3)
    for c in range(cells):
        for copy in range(repeats):
            i = 30*((3*c+2)*repeats + copy)
            p, a, b = rows[i]
            q, d, e = rows[i+1]
            if copy >= repeats-2:
                b, e = e, b
            rows[i], rows[i+1] = (p, -a if c not in charged else a, b), (q, d, e)
    return rows


def physical(rng, decorated):
    cells, repeats = 3, 18
    old = diluted_ring(cells, repeats, {0})
    packets = print_native(old, decorated)[2]
    hidden, _ = transformed([row for packet in packets for row in packet], rng)
    rows, kind, mapping = recover_printed_junctions(hidden)
    checks = SignedFourChecks(rows)
    names = {v:i for i, v in enumerate(checks.sites)}
    matrix = [sum(1 << names[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    assert all(mask.bit_count() == 60 for mask in matrix)
    signed = Counter(v for slots in checks.slots.values() for v in slots)
    assert set(signed.values()) == {2*repeats}
    n = len(names)
    target = odd_target(checks.model.rows, checks.pivots)
    full = (1 << len(matrix))-1
    assert n == 45*cells and len(matrix) == 3*cells*repeats
    assert selected_solution(matrix, target, full, n) is None
    loss, high = tolerant_component_word(matrix, target, n)
    assert loss == repeats
    sample, kept = near_square_sample(matrix, n, rng)
    assert len(kept) == len(sample)
    sparse = [matrix[i] for i in kept]
    h = compress(target, kept)
    assert selected_solution(sparse, h, (1 << len(kept))-1, n) is None
    sparse_loss, chosen = tolerant_component_word(sparse, h, n)
    native = []
    for word in (high, chosen):
        colors = {v:1+2*((word >> i) & 1) for v, i in names.items()}
        profile = checks.profile(colors)
        assert sum(profile[p] != 2 for p in checks.pivots) == loss
        score, raw = checks.round_word(colors)
        _physical_word(hidden, rows, kind, mapping, raw, score)
        native.append(score)
    score, raw = native_opposite_word(checks)
    _physical_word(hidden, rows, kind, mapping, raw, score)
    assert score == 0
    return len(hidden), (len(sample), sparse_loss), (len(matrix), loss), native, score


def charged_factor():
    tests = 0
    for r in (2, 3, 4):
        rows = [1]*r + [2]*r + [3]*r
        h = (1 << (3*r))-1
        u = F(1, 3)
        actual = F()
        for s in range(1 << (3*r)):
            if selected_solution(rows, h, s, 2) is not None:
                actual += u**s.bit_count()*(1-u)**(len(rows)-s.bit_count())
        assert actual == 1-(1-(1-u)**r)**3
        w = (1-u)/(1+u)
        ratios = [sum(w**sum(parity(x & row) != bit for row in rows)
                      for x in range(4)) for bit in (0, 1)]
        assert ratios[1]/ratios[0] == (3*w**r+w**(3*r))/(1+3*w**(2*r))
        tests += 1 << (3*r)
    return tests


if __name__ == "__main__":
    rng = Random(765221)
    print("Exact support laws and stationary flows", exact_laws(rng), flush=True)
    print("Near-square union exponent and per-row degree tail", constants(), flush=True)
    near_square_finite(rng)
    print("Exact charged support and Gibbs factors", charged_factor(), flush=True)
    for decorated in (False, True):
        print("Hidden physical, sparse and full losses, rounded words, paired native", physical(rng, decorated),
              flush=True)
