"""Check signed dictator sections, the global roster guard, and complete returned words."""

from fractions import Fraction
from itertools import combinations
from random import Random
from unittest.mock import patch

import reading_exclusive_domains_on_the_complete_folded_sat_display as reader
from optimized_pivot_prices_for_odd_sat_characters import (
    CUTOFF, PASS_END, price_error, quiet_interval, reference_price,
)
from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_weighted_majority_on_one_joined_signed_sat_print import literal_loss, switched_source
from separating_genuine_folded_sat_mask_names import hidden_overlap_inventory


def complete_one_factor(hole, seed):
    """Use every proper nonsingleton change on a seven-point domain, with no origin passed."""
    rng = Random(seed)
    labels = [i for i in range(8) if i != hole]
    full = sum(1 << i for i in labels)
    masks = [i for i in range(256) if i & ~full == 0 and i == min(i, full ^ i)]
    physical = dict(zip(masks, rng.sample(range(800, 864), len(masks)), strict=True))
    gauge = {m: rng.getrandbits(1) for m in masks}
    axes = (13, 17, 89)
    order = rng.sample(range(3), 3)
    columns = {v: (k, rng.getrandbits(1)) for v, k in zip(axes, order, strict=True)}
    arms = [[[], []] for _ in axes]
    for j, v in enumerate(axes):
        k, shift = columns[v]
        for side in (0, 1):
            forced = sum(1 << i for i in labels if (i >> j & 1) == (side ^ shift))
            for a, b in combinations(masks, 2):
                diff = a ^ b
                if min(diff.bit_count(), (full ^ diff).bit_count()) < 2:
                    continue
                if diff & forced in (0, forced):
                    parity = int(diff & forced == forced) ^ gauge[a] ^ gauge[b]
                    arms[k][side].append((physical[a], physical[b], 1 ^ parity))
    clause = tuple(-v if hole >> j & 1 else v for j, v in enumerate(axes))
    center = {v: hole >> j & 1 for j, v in enumerate(axes)}
    # The orientation picked for a label may vary. Check agreement, up to
    # one constant sign per label, everywhere on this finite complete cube.
    section = reader.identify_section(tuple(sorted(physical.values())), arms, columns, [axes],
                                      {clause}, center, len(masks))
    assert section.holes == (hole,) and section.labels.keys() == set(labels)
    assert len(section.support) == 3
    for i, word in section.labels.items():
        offsets = {word[physical[m]] ^ gauge[m] ^ (m >> i & 1) for m in masks}
        assert len(offsets) == 1
    for m, v in physical.items():
        assert section.bits[v] == sum(section.labels[z][v] for z in section.support) % 2
    return sum(len(e) for arms_k in arms for e in arms_k)


def numerical_guards():
    size = 1 << 2400
    d, q, m, budget, required = reader.scope_parameters(size, 4)
    assert (d, q, m) == (2401, 625, size)
    assert budget == 625**2 * (1 << 2058) and size - required == (2*size)//35**4
    for count, u in ((size-1, 4), (q*size+1, 4), (0, 4), (11, 10**25)):
        try:
            reader.scope_parameters(count, u)
        except ValueError:
            continue
        raise AssertionError("unfit explicit scope was accepted")
    # Dominating geometric bounds at u=4 decrease thereafter.
    assert 16*175**4 < (1 << (25*(3**4-2)))
    assert 32*875**4*(1 << 50) < 1 << 7**3
    for u in range(28, 121):
        h = Fraction(1, 35**u)
        tau = 21*u*2**50*h
        assert 2*h + 3**u*tau < Fraction(1, 10**12)
        assert 5**u*h < Fraction(1, 2)
    assert 30*Fraction(101, 100)*Fraction(1, 10**12) < Fraction(1, 10**8)


def center_and_floor():
    rng = Random(29147)
    for trial in range(256):
        n = 5 + trial % 11
        rows = [tuple(v if rng.getrandbits(1) else -v for v in rng.sample(range(1, n+1), 3))
                for _ in range(2*n+trial%9)]
        rows += rows[:trial % 5]
        word = reader.eighth_occurrence_word(rows)
        assert 8*literal_loss(rows, word) <= len(rows)
    assert 8*PASS_END == 335_063_200_000
    hi = reference_price(quiet_interval(PASS_END)[0]) + price_error(10**10, PASS_END, acquired=False)
    assert hi + Fraction(30, 10**12) < Fraction(2812385, 10**6) < CUTOFF
    return float(hi + Fraction(30, 10**12))


def actual_words():
    trials = 0
    for exchange in (False, True):
        held = hidden_overlap_inventory(51291, exchange=exchange)
        source = switched_source(held.frames, 1)
        for decorated in (False, True):
            stream = printed_rows(source, decorated)
            for u in (4, 39_000_000_000):
                with patch.object(reader, 'occurrence_weighted_numbered_word', side_effect=AssertionError), \
                     patch.object(reader, 'binary_or_retained_numbered_word',
                                  wraps=reader.binary_or_retained_numbered_word) as incumbent, \
                     patch.object(reader, 'numbered_two_domain_word', wraps=reader.numbered_two_domain_word) as section:
                    word, cost = reader.numbered_exclusive_word(stream, u)
                assert (incumbent.call_count, section.call_count) == (1, 1)
                assert cost == literal_loss(stream, word) == int(exchange)
                candidates = reader.numbered_two_domain_word(stream).readouts['exclusive']
                assert any(result == (word, cost) for result in candidates)
                trials += 1
    return trials


if __name__ == '__main__':
    numerical_guards()
    print("One-eighth seed on 256 occurrence lists and complete signed upper", center_and_floor())
    edges = sum(complete_one_factor(h, 9137+h) for h in range(8))
    print('Eight anonymous 64-name charts, 56 phase comparisons, signed nonsingleton edges', edges)
    print('Public native word replays at both repetition arguments, roster precheck and actual costs', actual_words())
