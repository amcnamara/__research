"""Certify the native score margin and replay scores on named signed socket prototypes."""

from fractions import Fraction as F
from math import prod
from random import Random

import numpy as np

from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_noisy_typed_sweep_and_numbered_scores import scored_private
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from opposed_endpoint_choices_on_compact_sat_stars import reversal_or_cost
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import bulk_score, marked_slots


def certifying_prices():
    slope = F(3667, 16384)
    cross = F(5464125, 917504)
    base = F(57344, 121425)
    cut = F(45, 16)
    assert cross*base == cut
    for a in range(16):
        for b in range(16):
            u = F(a*b + (15-a)*(15-b), 225)
            assert reversal_or_cost(a, b) <= slope*(a+b-15) + cross*u
    eta = F(1, 2**25)
    removed = eta/(1-eta) + 2*eta/(1-eta)
    old = 4*eta + 2*eta + 2*eta/(1-eta) + 2*removed + 2*eta
    assert old*F(61, 59) < 32*eta < F(1, 10**6)
    gross = cut - cross*F(47, 100)
    mean_room = gross - 15*slope/F(10**6) - F(15, 10**6) - F(1, 10**5)
    deviation = F(1335, 100000)
    assert mean_room > deviation + F(1, 20000)
    d = F(DEGREE, 60)
    log_two_upper = F(694, 1000)
    rate = deviation**2*d/(15+10*deviation)
    assert rate - log_two_upper > F(6, 1000)
    measured_rate = 2*F(1, 400)**2*d
    assert measured_rate - log_two_upper > F(5, 100)
    mark_cut = F(187, 400)
    assert 1-2*(mark_cut+F(1, 400)) == F(6, 100)
    one_sweep = 1-(F(1, 2)-(F(85, 100)-F(71, 100))/4)/mark_cut
    assert one_sweep > F(53, 10000)
    return tuple(map(float, (gross, mean_room, rate, measured_rate, one_sweep)))


def typed_scores(lift, word):
    mask = (1<<lift.clones)-1
    means = {typ: F(lift.clones-2*((word>>start)&mask).bit_count(), lift.clones)
             for typ, start in lift.offsets.items()}
    signed = unsigned = 0
    for block, frame in enumerate(lift.frames):
        for j in range(225):
            count = lift.copies//225 + ((j-block*lift.copies) % 225 < lift.copies % 225)
            measured = [frame[s] for s in marked_slots(j)]
            bias = prod(means[abs(lit)] for lit in measured)
            unsigned += count*bias
            target = 1 if sum(lit < 0 for lit in measured) % 2 else -1
            signed += count*target*bias
    return signed/lift.pivots, unsigned/lift.pivots


def literal_scores(lift, word, seed):
    """Sample the comparison and ordinary costs jointly on all remaining pivot copies."""
    rng = np.random.default_rng(seed)
    addresses = [np.array([lift.copies//225 + ((j-block*lift.copies)%225 < lift.copies%225)
                           for j in range(225)], dtype=np.int64)
                 for block in range(len(lift.frames))]
    wrong = native = 0
    examples = []
    for j in (2, lift.copies+379, 3*lift.copies+473):
        block = j//lift.copies
        frame = lift.frames[block]
        addresses[block][j%225] -= 1
        names = [lift.slot(j, s) for s in range(60)]
        signs = [lit < 0 for lit in frame]
        bits = [((word>>i)&1) ^ sign for i, sign in zip(names, signs)]
        hits = [int(bits[i] == bits[i+1] == 0) for i in range(0, 60, 2)]
        wrong += 1 ^ (sum(bits[s] for s in marked_slots(j)) % 2)
        native += min(sum(hits[:15]), sum(hits[15:]))
        examples.append((j, names, signs, bits))
    stock = {}
    for (typ, sign), deck in lift.decks.items():
        local = (word>>lift.offsets[typ]) & ((1<<lift.clones)-1)
        stock[typ, sign] = [deck.remaining_ones(local), deck.left]
    for counts, frame in zip(addresses, lift.frames):
        def sample(slot, buckets):
            literal = frame[slot]
            key = abs(literal), literal < 0
            ones, total = stock[key]
            size = int(buckets.sum())
            raw = int(rng.hypergeometric(ones, total-ones, size))
            stock[key] = [ones-raw, total-size]
            truths = size-raw if literal < 0 else raw
            allocated = rng.multivariate_hypergeometric(buckets.ravel(), truths, method="marginals")
            return allocated.reshape(buckets.shape)

        w, loss = bulk_score(counts, sample)
        wrong += w
        native += loss
    assert all(v == [0, 0] for v in stock.values())
    return wrong, native, scored_private(examples)


def fixtures():
    for copies, seed in ((12, 8309), (20, 8311)):
        lift = FoldedLift(seed)
        rng = Random(seed+1)
        word = 0
        for j, typ in enumerate(lift.types):
            flip = sum(1<<i for i in rng.sample(range(lift.clones), 3 if j < copies else 4))
            word |= flip << lift.offsets[typ]
        advantage, _ = typed_scores(lift, word)
        wrong, loss, microscopic = literal_scores(lift, word, seed+2)
        assert advantage > F(6, 100)
        assert F(30967, 100000) < F(wrong, lift.pivots) < F(187, 400)
        assert 16*loss < 45*lift.pivots
        yield seed, float(advantage), wrong, loss, microscopic


if __name__ == "__main__":
    print("256 exact bank planes; gross/net room, native/mark rates, accepted sweep",
          certifying_prices(), flush=True)
    for record in fixtures():
        print("folded prototype seed, signed advantage, wrong marks, native score, physical clauses",
              record, flush=True)
