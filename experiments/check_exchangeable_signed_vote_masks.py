"""Fixed-count literal-vote masks on the eight-packet switched OR printer."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from parity_scores_at_five_row_junctions import COLD, thermal_table
from signed_literal_votes_on_matching_error_sources import (
    MajorityParityRepair, balanced_layer_corner, switched_corners, typed_configuration,
)


SIDE = 4
PART = (1 << SIDE) - 1


def source_fixture():
    rng = Random(850517)
    typed = tuple(typed_configuration(SIDE, 8, rng))
    layer_masks = [balanced_layer_corner(int(i >= 33), i if i < 33 else i-33) for i in range(64)]
    relative_masks = [layer_masks[(i//(24*SIDE)) % 64] for i in range(len(typed))]
    matching, used = [], set()
    for i, (row, _, reserved) in enumerate(typed):
        assert not reserved
        if used.isdisjoint(row):
            used.update(row)
            matching.append(i)
    assert len(matching) == SIDE
    switch = rng.getrandbits(3*SIDE)
    rows = switched_corners(typed, matching, switch, rng, relative_masks=relative_masks)
    model = MajorityParityRepair(rows)
    types = sum(1 << v for v in range(3*SIDE) if v % SIDE >= SIDE//2)
    votes = model.literal_vote(rng)
    assert votes == switch ^ types and model.ordinary_loss(switch) == 0
    assert model.degree == 12288 and len(rows) == SIDE*model.degree
    expected_shifts = {sum(PART << (j*SIDE) for j in range(3) if g >> j & 1)
                       for g in (0, 3, 5, 6)}
    assert set(model.shifts) == expected_shifts
    masks = Counter()
    ones = [0]*(3*SIDE)
    for i, row in enumerate(rows):
        mask = 0
        for part, lit in enumerate(row):
            site = abs(lit)-1
            assert site//SIDE == part
            bit = int(lit < 0) ^ (votes >> site & 1)
            mask |= bit << part
            ones[site] += bit
        if i not in matching:
            assert mask == relative_masks[i]
        masks[mask] += 1
    assert min(masks.values()) >= 7*len(rows)//64-len(matching)
    ideal = 33*model.degree//64
    assert all(ideal-1 <= v <= ideal+1 for v in ones)
    return model, votes, switch, masks, ones, len(matching)


def counts(mask):
    return tuple(((mask >> (j*SIDE)) & PART).bit_count() for j in range(3))


def orbit_means(model, votes, masks, scores):
    orbits = defaultdict(list)
    for word, value in enumerate(scores):
        orbits[counts(word)].append(value)
    means = {}
    shift_checks = 0
    for k, values in orbits.items():
        assert len(values) == prod(comb(SIDE, v) for v in k)
        means[k] = F(sum(values), len(values))
        histogram_mean = sum(F(weight*prod(v if h >> j & 1 else SIDE-v
                                           for j, v in enumerate(k)), SIDE**3)
                             for h, weight in masks.items())
        assert histogram_mean == means[k] >= F(7*model.size, 64)-SIDE
        passes = sum(32*v < 3*model.size for v in values)
        assert F(passes, len(values)) <= 1-F(SIDE, 23000)
    for g in model.shifts:
        shifted = defaultdict(list)
        for mask in range(len(scores)):
            shifted[counts(mask)].append(scores[mask ^ g])
        for k, values in shifted.items():
            after = tuple(SIDE-v if (g >> (j*SIDE)) & 1 else v for j, v in enumerate(k))
            assert Counter(values) == Counter(orbits[after])
            assert sum(min(v, SIDE-v) for v in k) == sum(min(v, SIDE-v) for v in after)
            shift_checks += 1
    assert 32*min(model.ordinary_loss(votes ^ g) for g in model.shifts) >= 3*model.size
    return means, shift_checks


def swap_ranges(model, ones, scores):
    checked = edits = 0
    for mask, value in enumerate(scores):
        for u, t in enumerate(ones):
            if not (mask >> u & 1):
                delta = scores[mask ^ (1 << u)]-value
                assert -(model.degree-t) <= delta <= t
                edits += 1
        for part in range(3):
            for u, v in combinations(range(SIDE*part, SIDE*(part+1)), 2):
                if mask >> u & 1 or not (mask >> v & 1):
                    continue
                delta = scores[mask ^ (1 << u) ^ (1 << v)]-value
                assert -(model.degree-ones[u]+ones[v]) <= delta <= ones[u]+model.degree-ones[v]
                assert abs(delta) <= model.degree+2  # no reserved packet on this fixture
                checked += 1
    return checked, edits


def coupling_checks(model, scores):
    """Couple each pair of next choices, with every fixed word on both other parts."""
    checked = continuations = 0
    positions = set(range(SIDE))
    for k in range(SIDE+1):
        minority = min(k, SIDE-k)
        for depth in range(minority):
            for prefix in permutations(range(SIDE), depth):
                avail = positions-set(prefix)
                fixed = sum(1 << i for i in prefix)
                for a, b in combinations(sorted(avail), 2):
                    def possibilities(chosen):
                        return {fixed | (1 << chosen) | sum(1 << i for i in rest)
                                for rest in combinations(sorted(avail-{chosen}), minority-depth-1)}
                    pairs = []
                    for mask in possibilities(a):
                        image = mask if mask >> b & 1 else mask ^ (1 << a) ^ (1 << b)
                        pairs.append((mask, image))
                    assert {image for _, image in pairs} == possibilities(b)
                    assert all((v ^ w).bit_count() in (0, 2) for v, w in pairs)
                    changed = sum(v != w for v, w in pairs)
                    assert F(changed, len(pairs)) == F(SIDE-minority, SIDE-depth-1)
                    continuations += len(pairs)
                    for part in range(3):
                        shift = part*SIDE
                        others = [j*SIDE for j in range(3) if j != part]
                        for x, y in product(range(PART+1), repeat=2):
                            base = (x << others[0]) | (y << others[1])
                            if k > SIDE//2:
                                base |= PART << shift  # minority picks are zeros here
                            total = sum(scores[base ^ (v << shift)]-scores[base ^ (w << shift)]
                                        for v, w in pairs)
                            assert abs(total) <= changed*(model.degree+2)
                            checked += 1
    return checked, continuations


def same_marginals_control(scores, means):
    # A common singleton index across all parts. Each part is uniform given its count.
    masks = [sum(1 << (j*SIDE+i) for j in range(3)) for i in range(SIDE)]
    assert all({(v >> (j*SIDE)) & PART for v in masks} == {1 << i for i in range(SIDE)}
               for j in range(3))
    triple = sum(1 << (j*SIDE) for j in range(3))
    joint = F(sum((v & triple) == triple for v in masks), len(masks))
    assert joint == F(1, SIDE) != F(1, SIDE**3)
    correlated = F(sum(scores[v] for v in masks), len(masks))
    assert correlated != means[1, 1, 1]
    return correlated, means[1, 1, 1]


def native_cutoff(model, switch):
    assert model.ordinary_loss(switch) == 0 and COLD == F(1, 2**256)
    printed = 0
    for decorated, floor in ((False, 18), (True, 36)):
        anchor, last, blocks = print_native(model.rows, decorated)
        assert anchor == 3*SIDE+1 and last == anchor+(10+3*decorated)*model.size
        stride = 5+2*decorated
        for row, block in zip(model.rows, blocks, strict=True):
            assert len(block) == 19+6*decorated
            assert tuple(block[stride*j][2] for j in range(3)) == row
            printed += len(block)
        del blocks
        weights = thermal_table(decorated, COLD)
        assert min(weights[1:]) >= floor
        assert all(w < 8*floor*COLD**(j == 0) for j, w in enumerate(weights))
        # Each word of loss >= 3s/32 carries <= (8 floor)^s 2^(-24s).
        # The perfect word contributes >= floor^s, and the anchor factor is common.
        assert 3*SIDE + 3*model.size - 24*model.size <= -18*model.size
    return printed


def constants():
    d = 12288
    delta = F(7, 64)-F(1, 128)-F(1, d)-F(1, 512)-F(3, 32)
    assert delta == F(3, 512)-F(1, d)
    # The full allowed reserve changes at most D/128 incidences per site.
    width = 1+F(1, 128)+F(2, d)
    coefficient = 4*delta**2/(3*width**2)
    assert coefficient > F(1, 23000) > F(1, 98304)
    # Exercise one complete reservation period, including the two opposite
    # extremal matching changes at the sites of a transposition.
    degree = 128*64*24
    reserve = degree//128
    regular = 33*(degree-reserve)//64
    endpoints = (regular-1, regular+reserve+1)
    assert max(degree+t-v for t, v in product(endpoints, repeat=2)) == degree+reserve+2
    return coefficient


if __name__ == "__main__":
    model, votes, switch, masks, ones, marked = source_fixture()
    scores = [model.ordinary_loss(votes ^ mask) for mask in range(1 << (3*SIDE))]
    means, shifts = orbit_means(model, votes, masks, scores)
    swaps, edits = swap_ranges(model, ones, scores)
    conditional, paired = coupling_checks(model, scores)
    correlated, product_mean = same_marginals_control(scores, means)
    native = native_cutoff(model, switch)
    print(f"{model.size} signed rows, {marked} matching errors, {len(scores)} word scores.")
    print(f"{len(means)} count orbits, {shifts} shifted orbits, {swaps} swaps, {edits} edits.")
    print(f"{paired} paired continuations, {conditional} conditional-mean comparisons.")
    print(f"Common-singleton mean {correlated}, joint-invariant mean {product_mean}.")
    print(f"{native} native rows on both printers; reserved bound {constants()} > 1/23000.")
