"""Exact four-point spectra, printed query layers, membership checks and stopped guide prices."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from coherent_sign_reads_for_a_hidden_witness import PrintedTagOracle, TagInterrogation
from completing_balanced_physical_witnesses import affine_chain
from four_classical_checks_after_sign_interrogation import (
    FourCheckedTags, characteristic, compressed_projection, eigen_intervals, first_zero_budget,
    four_hit, four_list_orbits, maximizing_list, principal_minors,
)
from one_hidden_witness_and_latin_source_operations import outlier_source, outlier_word
from passive_packet_perfect_sample import coin
from retained_witnesses_for_exact_balanced_completion import AffineWitnesses, partition_source


def all_spectra():
    rows = []
    total = Counter()
    expected = {5:(47, (2, 2, 6)), 6:(103, (2, 2, 2)),
                7:(203, (2, 2, 2)), 8:(373, (2, 2, 2))}
    for k in range(5, 9):
        orbits = list(four_list_orbits(k))
        assert len(orbits) == expected[k][0]
        assert sum(m for _, m in orbits) == comb(1 << k, 4)
        total['four-subsets represented'] += comb(1 << k, 4)
        total['isometry classes'] += len(orbits)
        for b in (1, 2, 3):
            optimum = four_hit(k, b)
            cap = optimum*(1 << k)
            assert cap.denominator == 1
            cap = cap.numerator
            exact_classes = 0
            for words, _ in orbits:
                gram = compressed_projection(k, b, words)
                shift = tuple(tuple((cap if i == j else 0)-v for j, v in enumerate(row))
                              for i, row in enumerate(gram))
                all_minors = principal_minors(shift)
                assert min(v for group in all_minors for v in group) >= 0
                winner = all_minors[-1][0] == 0
                assert winner == maximizing_list(k, b, words)
                exact_classes += winner
                intervals = eigen_intervals(characteristic(gram), k)
                for lo, hi in intervals:
                    assert 0 <= lo <= hi <= 1 and hi-lo <= F(1, (1 << k)*4096)
                trace = F(sum(gram[i][i] for i in range(4)), 1 << k)
                assert sum(lo for lo, _ in intervals) <= trace <= sum(hi for _, hi in intervals)
                if winner:
                    assert intervals[0][0] <= optimum <= intervals[0][1]
                total['certified eigenvalues'] += 4
                total['nonempty principal minors'] += 15
            assert exact_classes == expected[k][1][b-1]
            rows.append((k, b, str(optimum), exact_classes))
        for b in range(k+1):
            scheme = TagInterrogation(k, b)
            masks = [s for s in range(1 << k) if s.bit_count() <= b]
            assert all(scheme.kernel(a.bit_count()) == sum((-1)**((a&s).bit_count() % 2) for s in masks)
                       for a in range(1 << k))
            cap = int(four_hit(k, b)*(1 << k))
            for words, _ in orbits:
                gram = compressed_projection(k, b, words)
                shifted = tuple(tuple((cap if i == j else 0)-v for j, v in enumerate(row))
                                for i, row in enumerate(gram))
                minors = principal_minors(shifted)
                assert min(x for group in minors for x in group) >= 0
                assert (minors[-1][0] == 0) == maximizing_list(k, b, words)
                total['all-budget equality tests'] += 1
    return rows, dict(total)


class MeasuredRank:
    def __init__(self, rank, suffix):
        self.draws = iter((rank, suffix))

    def randrange(self, stop):
        result = next(self.draws)
        assert 0 <= result < stop
        return result


def printed_circuits():
    rng = Random(110498)
    base_sites, base, common_draw = affine_chain(1)
    common = AffineWitnesses(base_sites, base)
    p = F(1, common.size+1)
    e = 3*p*p
    checked = Counter()
    for k in range(5, 9):
        for secret in range(1 << k):
            _, rows = outlier_source(base_sites, base, k, secret)
            masks = literal_masks(rows)
            special = outlier_word(base_sites, k, secret)
            suffix = secret >> (k-2)
            for b, folded in product((1, 2, 3), (False, True)):
                pivot = suffix & 1
                prefix = secret % (1 << (k-2))
                if folded and pivot:
                    prefix ^= (1 << (k-2))-1
                scheme = FourCheckedTags(base_sites, k, common.size+1, b, folded=folded)
                oracle = PrintedTagOracle(rows, len(base), base_sites)
                amplitudes = scheme.circuit.amplitudes(scheme.query_oracle(oracle))
                assert oracle.calls == min(k-2, b)
                assert amplitudes[prefix]**2 == (scheme.circuit.volume << (k-2))*four_hit(k, b)
                for guess, value in enumerate(amplitudes):
                    phase = (-1)**(scheme.circuit.reads*pivot) if folded else 1
                    assert value == phase*scheme.circuit.kernel((guess^prefix).bit_count())
                checked['actual Walsh amplitudes'] += len(amplitudes)

                def test(word):
                    nonlocal checks
                    checks += 1
                    checked['literal row scores'] += len(rows)
                    valid = loss(masks, word) == 0
                    assert valid == (word == special)
                    return valid

                # Force the true prefix, each cyclic test order, and one observable miss.
                guesses = [prefix]
                miss = next((i for i, a in enumerate(amplitudes) if i != prefix and a), None)
                if miss is not None:
                    guesses.append(miss)
                for guess in guesses:
                    rank = sum(a*a for a in amplitudes[:guess])
                    for start in range(4):
                        checks = 0
                        oracle = PrintedTagOracle(rows, len(base), base_sites)
                        answer = scheme.inspect(oracle, test, MeasuredRank(rank, start))
                        assert answer == (special if guess == prefix else None)
                        assert checks == (1+(suffix-start) % 4 if guess == prefix else 4)
                        assert oracle.calls == min(k-2, b)
                        checked['forced measurement/check paths'] += 1
                h = scheme.coverage
                run = min(F(1), p/h)
                fill = (p-h)/(1-h) if h < p else F(0)
                guide_mass = (1-run*h)*fill
                assert run*h+guide_mass == p and (1-p)/common.size == p
                assert guide_mass/e == scheme.guide_price(e)

                def guide(r):
                    return special if coin(e, r) else common_draw(r)
                checks = 0
                oracle = PrintedTagOracle(rows, len(base), base_sites)
                w = scheme.draw(common_draw, guide, oracle, test, rng)
                assert not loss(masks, w) and checks <= 4 and oracle.calls <= b
                checked['corrected named witnesses'] += 1
    return dict(checked)


def growing_prints():
    rng = Random(720601)
    base_n, base, _ = affine_chain(11)
    inputs = [(base_n, base, 84)]
    for primary in (12, 24, 48, 96, 192):
        n, rows = partition_source(primary, Random(primary))
        inputs.append((n, rows, n))
    budgets = []
    for n, base, k in inputs:
        code = AffineWitnesses(n, base)
        d = len(code.basis)
        target = F(1, code.size+1)
        four = first_zero_budget(k, code.size+1, 4)
        one = first_zero_budget(k, code.size+1, 1)
        assert four == one-1
        assert four_hit(k, four-1) < target <= four_hit(k, four)
        guide = (d+1)*target**2
        one_calls = (target-TagInterrogation(k, four).hit)/guide
        floor = (one_calls.numerator//one_calls.denominator).bit_length()-1
        tag = rng.getrandbits(k)
        _, rows = outlier_source(n, base, k, tag)
        masks = literal_masks(rows)
        assert not loss(masks, outlier_word(n, k, tag))
        assert loss(masks, outlier_word(n, k, tag^1)) == 1
        assert not loss(masks, code.uniform(rng))
        budgets.append((k, d, one, four, floor))
    for k in range(3, 43):
        for d in range(1, k+1):
            one = first_zero_budget(k, (1 << d)+1, 1)
            four = first_zero_budget(k, (1 << d)+1, 4)
            assert 0 <= one-four <= 1
    return budgets


if __name__ == "__main__":
    spectra, counts = all_spectra()
    print("four-tag optima and maximizing orbits", spectra, flush=True)
    print("spectral certificates", counts, flush=True)
    print("literal circuit and guide costs", printed_circuits(), flush=True)
    print("signs, dimension, one/four first budgets, one-check log2 guide floor", growing_prints())
