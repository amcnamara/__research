"""Check the phase cover, exact native masses, and shuffled named output on both printers."""

from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import Random

from check_recovering_signed_five_row_paths import literal_loss, scramble
from check_sat_loss_at_five_row_junctions import clause_weight
from parity_scores_at_five_row_junctions import COLD
from sampling_decoded_balanced_vote_layers import DecodedVoteLaw, integer_row_weights, nearest_centers
from signed_literal_votes_on_matching_error_sources import switched_corners
from spectral_repair_on_unsubdivided_vote_layers import balanced_rows


def signed_fixture(rounds):
    typed, masks = [], []
    for parity, schedule in ((0, (1,2,4,7)*rounds+(7,)),
                             (1, (0,3,5,6)*(rounds-1)+(3,5,6))):
        for mask in schedule:
            for pattern in range(8):
                if pattern.bit_count()%2 == parity:
                    row = tuple(1+2*j+((pattern >> j)&1) for j in range(3))
                    typed.append((row, pattern, False))
                    masks.append(mask)
    return switched_corners(typed, [0, len(typed)-1], 17, Random(83), relative_masks=masks)


def components(mask, ports):
    unseen = {i for i in range(len(ports)) if mask >> i & 1}
    result = []
    while unseen:
        boundary = {unseen.pop()}
        group = set(boundary)
        while boundary:
            boundary = unseen & set().union(*(ports[i] for i in boundary))
            group.update(boundary)
            unseen.difference_update(boundary)
        result.append(sum(1 << i for i in group))
    return result


def cover_test():
    # Exercise disconnected supports, cells tied on their faces, and substantial overshoot.
    rng = Random(174)
    comparisons = ties = overshoots = 0
    for size in range(3, 10):
        for _ in range(7):
            code = sorted(rng.sample(range(1 << size), min(6, 1 << size)))
            ports = [set() for _ in range(size)]
            for i, j in combinations(range(size), 2):
                if not rng.randrange(8):
                    ports[i].add(j)
                    ports[j].add(i)
            def energy(word):
                return word.bit_count()+sum((i+2*j+1) for i in range(size) for j in ports[i]
                                            if i < j and word >> i & word >> j & 1)
            for y in range(1 << size):
                nearest = nearest_centers(y, code)
                owners = []
                for g in code:
                    parts = components(y^g, ports)
                    admitted = all(g in nearest_centers(g^part, code) for part in parts)
                    if admitted:
                        assert energy(y)-energy(g) == sum(energy(g^part)-energy(g) for part in parts)
                        owners.append(g)
                    comparisons += 1
                assert set(nearest) <= set(owners)
                ties += len(nearest) > 1
                overshoots += len(owners) > len(nearest)
    assert ties and overshoots
    return comparisons, ties, overshoots


def raw_masses(decorated):
    rows = signed_fixture(3)
    law = DecodedVoteLaw(rows, decorated, verify_gap=True)
    unit, weights = integer_row_weights(decorated)
    for bits in range(8):
        truth = tuple((bits >> j)&1 for j in range(3))
        assert unit*weights[sum(truth)] == 2*clause_weight(truth, COLD, decorated)
    direct = []
    for y in range(64):
        counts = [0]*4
        for row in rows:
            counts[sum(((y >> (abs(v)-1))&1) ^ (v < 0) for v in row)] += 1
        assert tuple(counts) == law.histogram(y)
        direct.append(prod(w**k for w,k in zip(weights, counts)))
    chart_sum = admitted = correction = 0
    for g, gas in zip(law.centers, law.gases):
        activity = {}
        for y, mass in enumerate(direct):
            parts = components(y^g, gas.ports)
            for part in parts:
                if part not in activity:
                    activity[part] = law.activity(g, part)
                    assert activity[part] <= F(1, 1 << (7*law.degree*part.bit_count()))
            relative = prod((activity[part] for part in parts), start=F(1))
            if relative:
                assert direct[g]*relative == mass
                chart_sum += mass
                admitted += 1
            if nearest_centers(y, law.centers)[0] == g:
                assert relative > 0
                correction += mass
    total = sum(direct)
    assert correction == total
    overlap = F(1, 1 << ((7*law.degree-3)*law.side))
    assert total <= chart_sum <= (1+overlap)*total
    expected = 2*unit**len(rows)*total
    for epsilon in (F(1,20), F(1,1000), overlap):
        lo, hi = law.partition_interval(epsilon)
        assert lo <= expected <= hi <= (1+epsilon)*lo
        if epsilon == overlap:
            assert lo == hi == expected
    return 64*4, admitted, len(rows), expected.numerator.bit_length()


def full_draws(decorated):
    rng = Random(5902+decorated)
    # The source uses an actual 64-layer packet, all twelve stubs, and a nonempty matching.
    clauses, marked = balanced_rows(2, 1, 319, matching=True)
    assert marked
    printed, rename = scramble(clauses, decorated, rng)
    law = DecodedVoteLaw.from_printed(printed, verify_gap=True)
    observed = {abs(v) for row in printed for v in row}
    raw = {abs(v) for row in clauses for v in row}
    scores, anchors = [], set()
    for _ in range(4):
        word = law.sample_exact(rng)
        assert set(word) == observed and set(word.values()) <= {0,1}
        original = {v: word[abs(rename(v))] ^ (rename(v)<0) for v in raw}
        scores.append((literal_loss(clauses, original), literal_loss(printed, word)))
        anchor = rename(max(raw)+1)
        anchors.add(word[abs(anchor)] ^ (anchor<0))
    assert all(native >= source for source,native in scores)
    return len(clauses), len(printed), len(observed), scores, sorted(anchors)


if __name__ == "__main__":
    print("chart memberships, tied words, words admitted outside the nearest cells", cover_test(), flush=True)
    try:
        DecodedVoteLaw(signed_fixture(2), verify_gap=True)
    except ValueError as error:
        assert "nearest-center loss" in str(error)
    else:
        raise AssertionError("an insufficient native gap passed explicit verification")
    for decorated in (False, True):
        print("literal chart atoms, positive terms, source rows, numerator bits", decorated,
              raw_masses(decorated), flush=True)
        print("source rows, shuffled microscopic rows/names, full scores, anchor values", decorated,
              full_draws(decorated), flush=True)
