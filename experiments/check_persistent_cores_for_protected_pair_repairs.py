"""Support pruning, fixed-degree expansion bounds and the signed 960-site literal fixture."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

from check_parity_scores_at_five_row_junctions import realize_source_word
from opposed_pairs_and_source_component_flips import (
    MIXED_CORNERS, loose_packet_tree, reach_probability, truth,
)
from persistent_cores_for_protected_pair_repairs import latin_fixture, peel_singleton_core, singleton_rows


def constants():
    frames = stubs = 0
    for seed in range(8):
        for i in range(3):
            forcing = sum((seed ^ c) in (1 << i, 7 ^ (1 << i)) for c in MIXED_CORNERS)
            assert forcing == (0 if (seed ^ (1 << i)) in (0, 7) else 2)
            frames += 6
    for n in range(1, 20):
        for sites in range(n+1):
            for k in range(13):
                assert F(comb(24*sites, k), comb(24*n, k)) <= F(sites, n)**k
                stubs += 1
    r, alpha = F(1, 256), F(1, 512)
    assert 1-(1-F(5, 32))**2-3*r > F(1, 4)
    cost = F(6144, 8)*r-48*3*r*F(7, 10)
    entropy = 3*F(7, 10)+3*r*(1+8*F(7, 10))
    assert cost-entropy > F(2, 5)
    e_upper = F(11, 4)
    assert e_upper/alpha*(e_upper*6144*alpha/48)**48 < F(1, 1000)
    return frames, stubs


def tiny_cores():
    rows = loose_packet_tree(2, MIXED_CORNERS)
    names = range(1, 6)
    subsets = [frozenset(i for i in names if (mask >> (i-1)) & 1) for mask in range(32)]
    tests = lifts = 0
    for seed in range(32):
        directed = singleton_rows(rows, seed)
        for minimum in (1, 2, 3):
            core = peel_singleton_core(rows, seed, minimum)
            good = []
            for subset in subsets:
                counts = Counter(head for head, a, b in directed if {head, a, b} <= subset)
                if all(counts[v] >= minimum for v in subset):
                    good.append(subset)
            assert core == frozenset().union(*good)
            tests += 32
            for y in range(32):
                if reach_probability(rows, seed, y):
                    changed = core & subsets[seed ^ y]
                    double = sum(sum(abs(v) in changed for v in row) >= 2 for row in rows)
                    assert double >= minimum*len(changed)
                    lifts += 1
    return tests, lifts


def truth_mask(row, word):
    return sum(truth(v, word) << j for j, v in enumerate(row))


def one_round_exponent(mask_at_seed, mask_at_target):
    if mask_at_seed in (0, 7):
        return 0
    if mask_at_target in (0, 7):
        raise ValueError("target destroys an initially mixed row")
    return int(mask_at_target not in (mask_at_seed, mask_at_seed ^ 7))


def latin_controls():
    rows, x = latin_fixture()
    names = frozenset(range(1, 961))
    core = peel_singleton_core(rows, x)
    assert core == names-{1} and peel_singleton_core(rows, x ^ 1) == names
    heads = Counter(head for head, a, b in singleton_rows(rows, x) if {head, a, b} <= core)
    assert min(heads[v] for v in core) == 57
    pairs = {tuple(sorted(p)) for row in rows for p in combinations(map(abs, row), 2)}
    assert len(pairs) == 3*len(rows)
    full = (1 << 960)-1
    words = (x, x ^ full, x ^ 1, x ^ 1 ^ full, 0, full)
    losses = [0]*len(words)
    direct = single = newly_mixed = 0
    for row in rows:
        masks = [truth_mask(row, w) for w in words]
        for i, bits in enumerate(masks):
            losses[i] += bits == 0
        direct += one_round_exponent(masks[0], masks[4])
        single += one_round_exponent(masks[0], masks[2])
        newly_mixed += masks[0] in (0, 7) and masks[2] not in (0, 7)
    assert losses == [12759, 13096, 12707, 13044, 0, 0]
    assert (direct, single, newly_mixed) == (51054, 216, 104)
    assert 3*len(rows) == 32*9600 and all(v > 9600 for v in losses[:4])
    # Replay named rows spread over the actual Latin source and all six candidate words.
    excerpt = rows[::503] + rows[:16]
    printed = sum(realize_source_word(excerpt, word, dec) for word in words for dec in (False, True))
    return len(pairs), 6*len(rows), tuple(losses), printed


def main():
    frames, stubs = constants()
    tests, lifts = tiny_cores()
    pairs, atoms, losses, printed = latin_controls()
    fourth, fifth = (F(3, 4)*F(15, 16)**t for t in (4, 5))
    assert fifth < F(9, 16) < fourth
    print('literal frames', frames, 'without-replacement controls', stubs,
          'candidate cores', tests, 'available target comparisons', lifts)
    print('distinct Latin pairs', pairs, 'signed source rows evaluated', atoms,
          'six original losses', losses, 'printed native rows', printed)


if __name__ == '__main__':
    main()
