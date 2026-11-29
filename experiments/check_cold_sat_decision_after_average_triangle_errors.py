"""Finite frozen error tables, decision margins, and literal roles of the final callback."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from random import Random

from calibrating_cold_sat_masks_with_minimal_independent_lists import odd_mask_circuit
from check_full_restriction_temperature_margins import log_interval
from cold_sat_decision_with_average_triangle_calibration import calibrated_stream_trial


W = F(1,256)
U = F(255,257)


def numerical_margins():
    assert (1-U**2)/2 == F(512,66049)
    gap = U**2/2-F(1,4)
    exponent = 514*gap**2
    assert sum(exponent**j/factorial(j) for j in range(55)) > 10**12
    assert 1073*(F(8, 10**7)+F(1,10**12)) < F(1, 1000)
    _, log2_hi = log_interval(F(2))
    partition_gain, _ = log_interval(2/(1+W))
    skipped = F(1,10**9)
    defect = F(1,1000)
    yes = (-F(25,26)*log2_hi - (defect+30*F(1,2**50))*8*log2_hi
           + (1-skipped)*partition_gain)/U - 2*F('.001')
    no = ((F('.007')+2*defect+F(1041,59522000))/(1-F(1041,59522000))
          +skipped+2*F('.001'))
    assert yes > F('.0153') and no < F('.0111')
    assert F(59522,2)*F('.007')**2 > log2_hi
    return float(yes), float(no)


def exact_signed_scores():
    rows = (3, 5, 6, 9, 10)
    words = range(16)
    parity = [[(r & x).bit_count()%2 for r in rows] for x in words]
    tests = ratios = 0
    # One frozen correction table is reused at every earlier and marked position.
    for h, tag, correction in product((0, 13, 31), (0, 9, 24), (0, 17, 26)):
        errors = tag ^ correction
        for sequence in permutations(range(len(rows)), 4):
            prior = [F(1)]*16
            product_ratio = F(1)
            for j in sequence:
                expected_label = ((h ^ errors) >> j) & 1
                target_means = [int(bits[j] == expected_label) for bits in parity]
                correct = sum(p*b for p,b in zip(prior, target_means))/sum(prior)
                tagged_correct = sum(p for x,p in enumerate(prior) if
                                     (parity[x][j] ^ ((tag ^ correction) >> j & 1))
                                     == ((h >> j) & 1))/sum(prior)
                assert correct == tagged_correct
                product_ratio *= correct + (1-correct)*W
                prior = [p if b else p*W for p,b in zip(prior, target_means)]
                assert product_ratio == sum(prior)/16
                tests += 1
            changed = sum((errors >> j)&1 for j in sequence)
            genuine = sum(W**sum(bits[j] != ((h >> j)&1) for j in sequence) for bits in parity)/16
            assert W**changed*genuine <= product_ratio <= genuine/W**changed
            ratios += 1
    return tests, ratios


def permutation_counts():
    n, width = 6, 4
    rows = [sum(1<<i for i in s) for s in combinations(range(n), width)]
    triangle = odd_mask_circuit((1<<n)-1, width)
    from collections import Counter
    counts = Counter()
    for perm in permutations(range(n)):
        masks = tuple(sum(1<<perm[i] for i in range(n) if x & (1<<i)) for x in triangle)
        counts[masks] += 1
    ordered = {(a,b,a^b) for a in rows for b in rows if a^b in rows}
    assert set(counts) == ordered and len(set(counts.values())) == 1
    for roster in combinations(rows, 2):
        hits = sum(any(a in roster for a in tri) for tri in ordered)
        assert hits*len(rows) <= 3*len(roster)*len(ordered)
    return sum(counts.values()), len(ordered)


def full_trial():
    rng = Random(9016)
    rows = odd_mask_circuit((1<<90)-1)
    full = rows*32
    # This fixed tag table depends on the named masks seen by the isolated device.
    tag = lambda mask: ((mask & 0x555555).bit_count() + (mask % 7 == 1)) % 2
    final_calls = []
    def auxiliary(prior, marked, weight, coins):
        assert weight == W and len(prior) == 2
        (a, h), (b, k) = prior
        assert a^b == marked and h == k == 0
        sign = tag(a) ^ tag(b) ^ tag(marked)
        # Exact draw with a denominator independent of the particular triangle.
        wrong = coins.randrange(66049) < 512
        return sign ^ wrong
    def prefix(prior, marked, weight, coins):
        assert weight == W
        # Duplicate rows in this small population are legitimate. Sum over all
        # uniform assignments on the three disjoint thirty-site parity bundles.
        names = sorted({a for a, _ in prior} | {marked})
        patterns = [z for z in range(1<<len(names)) if len(names)<3 or z.bit_count()%2==0]
        index = {v:i for i,v in enumerate(names)}
        weights = [W**sum(((z >> index[a])&1) != (h ^ tag(a)) for a,h in prior) for z in patterns]
        p = sum(v for z,v in zip(patterns, weights) if ((z >> index[marked]) & 1)^tag(marked))/sum(weights)
        true_weights = [W**sum((z >> index[a])&1 for a,_ in prior) for z in patterns]
        direct = sum(v for z,v in zip(patterns, true_weights) if (z >> index[marked]) & 1)/sum(true_weights)
        bit = int(coins.randrange(p.denominator) < p.numerator)
        final_calls.append((len(prior), p, bit, direct))
        return bit
    for _ in range(21):
        score = calibrated_stream_trial(full, 0, 90, auxiliary, prefix, rng)
        assert score in (-1, 1)
        _, p, raw, direct = final_calls[-1]
        assert (1-p if raw != int(score < 0) else p) == direct
    lengths = [record[0] for record in final_calls]
    return len(lengths), min(lengths), max(lengths)


if __name__ == "__main__":
    print("Certified YES lower and NO upper", numerical_margins(), flush=True)
    print("Fresh signed means and changed partitions", exact_signed_scores(), flush=True)
    print("Frame permutations and ordered triangles", permutation_counts(), flush=True)
    print("Frozen-correction whole trials and observed prefix range", full_trial())
