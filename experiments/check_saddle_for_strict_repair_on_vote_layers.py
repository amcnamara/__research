"""Check the parity saddle and its signed-verifier readout on unsubdivided vote layers."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from signed_literal_votes_on_matching_error_sources import MajorityParityRepair, balanced_layer_corner
from spectral_repair_on_unsubdivided_vote_layers import balanced_rows
from spectral_starts_on_switched_matching_sources import SignedPairStart


def integer_means(word, shore_masks, type_word):
    side = shore_masks[0].bit_count()
    raw = [side - 2 * (word & mask).bit_count() for mask in shore_masks]
    typed = [side - 2 * ((word ^ type_word) & mask).bit_count() for mask in shore_masks]
    return raw, typed


def threshold_controls():
    degree = 1536 * 128**2
    # r = 1/(1+sqrt(32)) is the unique root here of 31r^2+2r-1.
    low, high = F(150221, 10**6), F(150222, 10**6)
    assert 31 * low**2 + 2 * low < 1 < 31 * high**2 + 2 * high
    penalty = F(1, 4800) + F(1, degree)
    cutoff = F(48849, 100000)
    assert (1 - high**2) / 2 - penalty > cutoff
    assert 2 * F(degree, 4800**2) > 3 * F(694, 1000)  # log(2)<.694
    assert F(31, 64) + F(1, 8 * 32) + penalty < cutoff
    assert F(2, 8) < F(9, 33)
    assert (1 - (1 - 2 * F(48, 1000))**3 / 32) / 2 + F(1, degree) < cutoff
    assert high**3 < F(1, 9)
    r0 = F(157, 1000)
    radial = lambda r: (1 - r**3 - (1-r)**3/32)/2
    assert radial(r0) - penalty > cutoff
    assert (1 + low**3 - (1-low)**3/32)/2 - penalty > cutoff
    for left, right in ((r0, F(1, 4)), (F(1, 4), F(94, 100))):
        gain = 3 * (1-right) * (left**2 - (1-left)**2 / 32) / 2
        assert gain > F(1, 800) + F(6, degree)
    assert 2 * F(degree, 800**2 * 25) > 3 * F(694, 1000)


def perturbation_profiles(side=96):
    """Enumerate distinct six-half edit counts inside the full n/8 basin."""
    def allocations(budget, slots):
        if slots == 0:
            yield ()
            return
        for value in range(budget + 1):
            for rest in allocations(budget - value, slots - 1):
                yield (value, *rest)

    maximum = tested = 0
    for edits in allocations(side // 8, 6):
        changes = [edits[i] + edits[i+1] for i in (0, 2, 4)]
        raw = [2 * (edits[i+1] - edits[i]) for i in (0, 2, 4)]
        typed = [side - 2*t for t in changes]
        numerator = 32 * side**3 - 32 * prod(raw) - prod(typed)
        assert numerator <= 31 * side**3 + 2 * sum(changes) * side**2
        maximum = max(maximum, numerator)
        tested += 1
    assert F(maximum, 64 * side**3) == F(31,64) + F(1,256)
    return tested


def complete_four_site_shores():
    """Every literal triple at its exact product frequency in each canonical layer."""
    rows = []
    side = 4
    for layer in range(64):
        parity = int(layer >= 33)
        mask = balanced_layer_corner(parity, layer - 33 * parity)
        for pattern in range(8):
            if pattern.bit_count() % 2 != parity:
                continue
            for local in product(range(2), repeat=3):
                sites = [1 + side * j + 2 * (pattern >> j & 1) + local[j] for j in range(3)]
                row = tuple(-v if (pattern ^ mask) >> j & 1 else v for j, v in enumerate(sites))
                rows.extend([row] * 3)
    return rows


def exact_profile():
    rows = complete_four_site_shores()
    repair = MajorityParityRepair(rows)
    side = 4
    shores = tuple(15 << (side * j) for j in range(3))
    typ = sum(12 << (side * j) for j in range(3))
    # Parity and gain only use unsigned scopes, but the multiplicity varies with type.
    scopes = Counter(tuple(abs(v) for v in row) for row in rows)
    ordinary = []
    counts = Counter()
    for word in range(1 << (3 * side)):
        a, c = integer_means(word, shores, typ)
        weight = repair.syndrome(word).bit_count()
        assert 64 * side**3 * weight == len(rows) * (32 * side**3 - 32 * prod(a) - prod(c))
        current = repair.syndrome(word)
        gain = sum(2 * (inc & current).bit_count() - repair.degree
                   for i, inc in enumerate(repair.incidences) if word >> i & 1)
        expected = sum((side-a[i])*a[(i+1)%3]*a[(i+2)%3] for i in range(3))
        assert 64 * side**3 * gain == len(rows) * (32 * expected - 3 * prod(c))
        twice = sum(count for row, count in scopes.items()
                    if sum((word >> (v-1)) & 1 for v in row) == 2)
        assert gain == repair.degree * word.bit_count() - 4 * twice
        ordinary.append(repair.ordinary_loss(word))
        if 100000 * weight <= 48849 * len(rows) and abs(prod(a)) * 10**18 < (150221 * side)**3:
            counts["below"] += 1
            # On this complete tensor the parity profile is exact even at this width.
            # Later crossing on a discrete cube can jump over the continuum saddle.
        if (word ^ typ).bit_count() <= side // 8:
            assert 32 * (weight * 64 - 31 * len(rows)) <= 64 * len(rows) * F(1, 8)
        if 32 * ordinary[-1] < 3 * len(rows):
            counts["pass"] += 1
            assert 9 * prod(a) > side**3
    # Count exactly how many marked words can visit a verified word by a strictly downhill path.
    reachable = set()
    for word in sorted(range(len(ordinary)), key=lambda v: repair.syndrome(v).bit_count()):
        weight = repair.syndrome(word).bit_count()
        if (32 * min(ordinary[word ^ g] for g in repair.shifts) < 3 * len(rows)
                or any(word ^ (1 << i) in reachable
                       and repair.syndrome(word ^ (1 << i)).bit_count() < weight
                       for i in range(3 * side))):
            reachable.add(word)
    return len(rows), len(ordinary), counts["pass"], counts["below"], len(reachable)


def replay(side):
    rows, _ = balanced_rows(side, 1, 319)
    model = SignedPairStart(rows, Random(1))
    repair = model.repair
    shores = tuple(sum(1 << i for i in group) for group in model.shores)
    typ = model.vote
    nrows = len(rows)
    cache = {}
    totals = Counter()
    for mask, center in product((None, *range(8)), (False, True)):
        for _, direction in model.directions(mask, center):
            for start in model.starts(direction):
                key = min(start ^ shift for shift in repair.shifts)
                if key not in cache:
                    first_pass = first_filter = None
                    for t, (word, weight, losses) in enumerate(repair.visits(Random(511), key)):
                        a, _ = integer_means(word, shores, typ)
                        if 32 * min(losses) < 3 * nrows and first_pass is None:
                            first_pass = t
                            g = repair.shifts[losses.index(min(losses))]
                            literal = sum(all(((word ^ g) >> (abs(v)-1) & 1) == int(v < 0)
                                              for v in row) for row in rows)
                            assert literal == min(losses)
                        if (abs(prod(a)) * 10**18 < (150221 * side)**3
                                and 100000 * weight <= 48849 * nrows and first_filter is None):
                            first_filter = t
                    cache[key] = first_pass, first_filter
                passing, filtered = cache[key]
                totals["pass"] += passing is not None
                totals["filter"] += filtered is not None
                totals["later"] += passing is not None and filtered is not None and passing >= filtered
                totals["starts"] += 1
    assert totals["starts"] == 288
    return side, nrows, len(cache), totals["starts"], totals["pass"], totals["filter"], totals["later"]


if __name__ == "__main__":
    threshold_controls()
    print("six-half profiles in the n/8 basin", perturbation_profiles(), flush=True)
    print("complete product rows, words, literal passes, low-side words, strictly reachable passes",
          exact_profile(), flush=True)
    for width in (8, 16, 32, 64):
        print("side, rows, start classes, starts, passes, low-side visits, later passes",
              replay(width), flush=True)
