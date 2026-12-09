"""Repeat the recovered signed stars at registered strength and score two complete words together."""

from random import Random

import numpy as np

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_cyclic_interfaces_on_the_original_planar_sat_source import grid_cycle
from check_few_field_draws_from_original_numbered_sat_stars import forced_tail, physical_pins
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds, partial_field
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT, PieceCactus
from joining_planar_sat_ground_counts_at_received_cuts import JoinedReference
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def checked_repeated_words(native, pinned, repeats, words):
    """Keep the observed signed addresses. Give copied pivots and their private bits fresh names."""
    owner = np.full(max(map(abs, native.mapping.values()))+1, -1, dtype=np.int32)
    counts = np.array([1 if mask & ~pinned == 0 else repeats for mask in native.rows], dtype=np.int32)
    pivot_index = {p: i for i, p in enumerate(native.checks.pivots)}
    for p, i in pivot_index.items():
        owner[abs(native.mapping[p])] = i
    cursor = max(abs(v) for row in native.source for v in row) + 1
    stride = 13 if native.decorated else 10
    for row in native.source:
        p, = {abs(v) for v in row}.intersection(pivot_index)
        for j in range(1, stride+1):
            owner[abs(native.mapping[cursor+j])] = pivot_index[p]
        cursor += stride
    eligible = (owner >= 0) & (counts[np.maximum(owner, 0)] == repeats)
    duplicate = np.flatnonzero(eligible)
    size = len(owner)
    offset = np.zeros(size, dtype=np.int32)
    offset[duplicate] = np.arange(len(duplicate), dtype=np.int32) + size
    bits = np.zeros(size, dtype=np.uint8)
    for k, word in enumerate(words):
        bits[np.fromiter(word, dtype=np.int32)] |= np.fromiter(word.values(), dtype=np.uint8) << k
    # One packed array assigns both proposed values at every emitted physical name.
    full = np.concatenate((bits, np.tile(bits[duplicate], repeats-1)))
    if len(full) >= 2**31:
        raise ValueError("the literal replay needs wider address columns")

    def score(address, sign):
        true = full[address] ^ sign
        code = 3 ^ (true[..., 0] | true[..., 1] | true[..., 2])
        return np.bincount(code.ravel(), minlength=4)

    histogram = np.zeros(4, dtype=np.int64)
    for start in range(0, len(native.printed), 1024):
        panel = np.asarray(native.printed[start:start+1024], dtype=np.int32)
        names = np.abs(panel)
        sign = np.asarray(3 * (panel < 0), dtype=np.uint8)
        owners = owner[names]
        pivot = owners.max(axis=1)
        assert np.all(pivot >= 0) and np.all((owners < 0) | (owners == pivot[:, None]))
        histogram += score(names, sign)
        keep = counts[pivot] > 1
        if np.any(keep):
            n, s = names[keep], sign[keep]
            own = owner[n] >= 0
            # Only shared exterior/anchor columns keep their old numeric values.
            base = np.where(own, offset[n], n)
            step = np.asarray(own * len(duplicate), dtype=np.int32)
            for first in range(0, repeats-1, 96):
                layer = np.arange(first, min(first+96, repeats-1), dtype=np.int32)
                physical = base + layer[:, None, None] * step
                histogram += score(physical, s)
    pivots = int(counts.sum())
    assert histogram.sum() == pivots * 30 * (25 if native.decorated else 19)
    return pivots, len(full)-1, int(histogram.sum()), (int(histogram[1]+histogram[3]),
                                                       int(histogram[2]+histogram[3]))


def registered():
    old = joined_diamonds(3)
    rich, _ = triangle_rich_cubic(old)
    field = partial_field(old, set(range(4)), seam=37)
    repeats = 2*len(rich) + 31
    for decorated in (False, True):
        case = independent_set_print(rich, decorated, repeats=1, seed=753900+decorated)
        pins = physical_pins(case, case.frame(field, Random(51273)))
        supplied = case.native.printed
        del case
        receiver = NumberedCyclicSAT(supplied)
        fixed = receiver.read_pins(pins)
        # Pinned-only factors are constant in the conditional law. On free terms
        # the temperature change here exactly repeats each signed short star.
        ref = receiver.condition(fixed, weight=grid_weight(COLD_CELL)**repeats)
        law = ref.spins
        fresh = ref.draw(Random(70231))
        positive = forced_tail(law)
        tail = ref.lift(law.parities(positive), Random(70232))
        logical = sum((((fresh & ref.bundles[v]).bit_count() % 2) ^ ref.gauge[v]) << i
                      for i, v in enumerate(ref.nodes))
        assert law.join.width == 2 and law.energy(logical) == law.floor < law.energy(positive)
        actual = ObservedFramePrices.received(receiver)
        words, expected = [], []
        for x in (fresh, tail):
            cost, word = receiver.native.complete(x)
            assert all(word[v] == b for v, b in pins.items())
            assert literal_loss(supplied, word, set(word)) == cost
            a, b, c = actual.prices(x).actual
            assert a+b+c == cost
            expected.append(repeats*(a+b)+c)
            words.append(word)
        pivots, addresses, clauses, scores = checked_repeated_words(receiver.native, receiver.fibers.pinned,
                                                                   repeats, words)
        assert scores == tuple(expected) and pivots == 389310
        print("registered cyclic file, decorated, R, P, addresses, clauses, positive gap, true scores",
              decorated, repeats, pivots, addresses, clauses, law.energy(positive)-law.floor, scores, flush=True)


def numbered_grid_cycle():
    old, field, size = grid_cycle(1, 3)
    rich, _ = triangle_rich_cubic(old)
    for decorated in (False, True):
        case = independent_set_print(rich, decorated, repeats=1, seed=611375+decorated)
        supplied = case.native.printed
        pins = physical_pins(case, case.frame(field, Random(36185)))
        del case
        receiver = NumberedCyclicSAT(supplied)
        fixed = receiver.read_pins(pins)
        ref = receiver.condition(fixed)
        law = ref.spins
        assert isinstance(law.join, PieceCactus) and law.join.width == 2
        assert [len(p.nodes) for p in law.join.pieces] == [size]*3
        incumbent = JoinedReference(receiver.fibers, fixed, ref.weight).spins
        assert len(incumbent.join.pieces) == 1 and (incumbent.floor, incumbent.g) == (law.floor, law.g)
        positive = forced_tail(law)
        named = ref.lift(law.parities(positive), Random(17469))
        score, word = receiver.native.complete(named)
        assert all(word[v] == b for v, b in pins.items())
        assert literal_loss(supplied, word, set(word)) == score
        print("shuffled grid-cycle file, decorated, old sites, pivots, clauses, acquired prices,"
              " gap and physical cost", decorated, len(old), len(receiver.fibers.records),
              len(supplied), law.price, incumbent.price, law.energy(positive)-law.floor, score, flush=True)
        del receiver, ref, law, incumbent, word, supplied


if __name__ == "__main__":
    registered()
    numbered_grid_cycle()
