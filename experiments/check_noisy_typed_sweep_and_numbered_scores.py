"""Four-phase, Bernstein and literal-score certificates for complementary signed socket menus."""

from fractions import Fraction as F
from math import comb
from random import Random

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from check_signed_closure_on_the_actual_regular_socket_lift import reduced_log
from check_unconditioned_three_occurrence_native_sources import literal_score
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, fair_loss_mass
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import bulk_score, measured_frame


def rate_checks():
    eps = F(1, 10000)
    worst = -100
    for i in range(300, 5000):
        l, r = F(i, 10000), F(i+1, 10000)
        entropy = -r*reduced_log(r)[0]-(1-r)*reduced_log(1-r)[0]
        q = min(1, (1+(1-2*l)**4+min(1-2*l, eps+2*r)**4)/2+F(1, 100000))
        worst = max(worst, entropy+F(119, 100)*reduced_log(F(q))[1])
    assert worst < -F(3, 1000)
    eps_word = F(601, 10000)
    mass = fair_loss_mass(15)
    mu = sum(i*x for i, x in enumerate(mass))
    variance = sum((i-mu)**2*x for i, x in enumerate(mass))
    collision = F(comb(60, 2), 2**32)
    uniform_margin = mu-435*(eps_word**2/4)**2-15*collision-15*F(1, 2**52)-F(45, 16)
    assert uniform_margin > F(425, 100000)
    assert variance < F(171, 100) and (1+eps_word**2)**30*variance+225*collision < 2
    r = F(3, 100)
    shell = -r*reduced_log(r)[0]-(1-r)*reduced_log(1-r)[0]
    cost = F(DEGREE, 60)*F(4, 1000)**2/(4+10*F(4, 1000))-shell
    assert cost > F(1, 10)
    return float(worst), float(variance), float(uniform_margin), float(cost)


def small_support_lemma():
    rng = Random(221)
    tests = 0
    for n in range(14, 22):
        full = (1 << n)-1
        for _ in range(20):
            x = sum(1 << i for i in rng.sample(range(n), n//2))
            # A one-bit coset displacement and a two-bit exceptional subspace.
            a, b, k = rng.sample(range(n), 3)
            generators = [1 << a, 1 << b, x ^ (1 << k), full]
            kernel = {0}
            for g in generators:
                kernel.update(w ^ g for w in tuple(kernel))
            centers = (0, full, x, full ^ x)
            assert all(min((w ^ c).bit_count() for c in centers) <= 3 for w in kernel)
            exc = (1 << a) | (1 << b) | (1 << k)
            for edge in (sum(1 << i for i in rng.sample(range(n), 4)) for _ in range(40)):
                if edge & exc or (edge & x).bit_count() % 2 == 0:
                    continue
                left = {w for w in kernel if (w & edge).bit_count() % 2 == 0}
                assert len(left)*2 == len(kernel)
                assert all(min(w.bit_count(), (w ^ full).bit_count()) <= 2 for w in left)
                tests += 1
    return tests


def literal_histogram():
    rng = np.random.default_rng(631)
    rows = 8231
    addresses = rng.integers(225, size=rows)
    truths = rng.integers(2, size=(60, rows))
    positive = np.zeros(rows, dtype=int)
    negative = positive.copy()
    parity = positive.copy()
    first = None

    def read(v, counts):
        nonlocal first
        if v % 2:
            index = (first, addresses, positive, negative, parity)
        else:
            index = (addresses, positive, negative, parity)
        histogram = np.zeros_like(counts)
        np.add.at(histogram, index, 1)
        assert np.array_equal(histogram, counts)
        selected = np.zeros_like(counts)
        np.add.at(selected, index, truths[v])
        if v % 2:
            tagged = addresses//15 == v//2 if v < 30 else addresses % 15 == v//2-15
            parity[:] ^= tagged*(first ^ truths[v])
            target = positive if v < 30 else negative
            target += (1-first)*(1-truths[v])
        else:
            first = truths[v]
        return selected

    result = bulk_score(np.bincount(addresses, minlength=225), read)
    assert result == (int((1-parity).sum()), int(np.minimum(positive, negative).sum()))
    return rows, result


def scored_private(examples):
    clauses = 0
    for _, names, signs, truths in examples:
        ext = {name+1: truth ^ sign for name, sign, truth in zip(names, signs, truths)}
        p = max(ext)+1
        literals = [(name+1)*(-1 if neg else 1) for name, neg in zip(names, signs)]
        rows = tuple((p if j < 30 else -p, literals[j], literals[j+1]) for j in range(0, 60, 2))
        raw = optimal_word(rows, ext)
        loss = literal_score(rows, raw)
        for decorated in (False, True):
            _, _, blocks = print_native(rows, decorated)
            full = lift_named_word(rows, raw, decorated)
            flat = [row for block in blocks for row in block]
            assert literal_score(flat, full) == loss
            clauses += len(flat)
    return clauses


def full_runs():
    runs = []
    clauses = 0
    for dirty, seed, observed in ((0, 801, (238734, 0)), (1, 802, (28566428, 160975085))):
        sample = measured_frame(8, dirty, seed)
        clauses += scored_private(sample.pop('examples'))
        assert sample['full'] == observed and sample['pivots'] == 57141120
        assert (16*observed[1] < 45*sample['pivots']) == (dirty == 0)
        runs.append(sample)
    for dirty in (0, 1):
        sample = measured_frame(2, dirty, 77, degree=60, probes=240)
        assert sample['full'] == sample['partial']
        clauses += scored_private(sample['examples'])
    return runs, clauses


if __name__ == '__main__':
    print('Four-phase exponent, fair variance, native margin and entropy slack', rate_checks(), flush=True)
    print('Rare-row coset deletions', small_support_lemma(), flush=True)
    print('Literal bulk histogram', literal_histogram(), flush=True)
    print('Full regular coupled scores and explicit native clauses', full_runs())
