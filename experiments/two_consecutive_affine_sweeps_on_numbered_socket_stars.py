"""Two exact consecutive truthful affine updates on one labelled signed socket matching."""

from collections import Counter
from random import Random

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_noisy_typed_sweep_and_numbered_scores import scored_private
from check_signed_closure_on_the_actual_regular_socket_lift import LeaveOneOut
from css_regular_recognition import linear_solve
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import (
    SignedSockets, literal_frames, marked_slots)


def increment(left, right, bank):
    """Four-bit counters for the two banks at both orientations of each word."""
    delta = 0
    for word in range(2):
        a, b = (left >> word) & 1, (right >> word) & 1
        if a == b:
            delta += 1 << (4*(4*word+2*a+bank))
    return delta


def four_native_scores(number, split):
    keys = np.array([0], dtype=np.int64)
    counts = np.array([number], dtype=np.int64)
    for pair in range(30):
        bank = int(pair >= 15)
        first = split(2*pair, counts, keys)
        joint = split(2*pair+1, first, keys)
        increments = {}
        for b in range(4):
            for a in range(4):
                step = increment(a, b, bank)
                if step in increments:
                    increments[step] += joint[b, a]
                else:
                    increments[step] = joint[b, a].copy()
        next_keys, next_counts = [], []
        for step, size in increments.items():
            active = size != 0
            next_keys.append(keys[active]+step)
            next_counts.append(size[active])
        raw_keys = np.concatenate(next_keys)
        raw_counts = np.concatenate(next_counts)
        order = np.argsort(raw_keys)
        sorted_keys = raw_keys[order]
        starts = np.r_[0, np.flatnonzero(np.diff(sorted_keys))+1]
        keys = sorted_keys[starts]
        counts = np.add.reduceat(raw_counts[order], starts)
    assert counts.sum() == number
    totals = []
    for limb in range(0, 8, 2):
        p = (keys >> (4*limb)) & 15
        n = (keys >> (4*(limb+1))) & 15
        totals.append(int(np.dot(counts, np.minimum(p, n))))
    return totals


def conditional_split(sizes, stock, flip, rng):
    """Uniformly split each occupied bucket into the four joint literal states."""
    draws = rng.multivariate_hypergeometric(stock, int(sizes.sum()), method='marginals')
    stock -= draws
    remain = sizes.copy()
    result = np.zeros((4, *sizes.shape), dtype=np.int64)
    positive = np.flatnonzero(draws)
    for code in positive[:-1]:
        take = rng.multivariate_hypergeometric(remain.ravel(), int(draws[code]), method='marginals')
        take = take.reshape(sizes.shape)
        result[code ^ flip] = take
        remain -= take
    if len(positive):
        result[positive[-1] ^ flip] = remain
    return result


def simulate(dirty, seed, *, blocks_per_frame=8, degree=DEGREE, menu_seed=815, steps=2):
    if steps < 2:
        raise ValueError('at least two consecutive updates are required')
    frames = literal_frames(blocks_per_frame, dirty)
    menu_rng = Random(menu_seed)
    orders = []
    for block in range(0, len(frames), 2):
        order = menu_rng.sample(range(60), 60)
        orders.extend((order, order))
        for j in range(0, 60, 2):
            reversal = menu_rng.getrandbits(1)
            for twin in (block, block+1):
                frames[twin][j] ^= reversal
                frames[twin][j+1] ^= reversal
    copies = degree
    clones = len(frames)
    pivots = copies*clones
    n = 60*clones
    rng = Random(seed)
    hist_rng = np.random.default_rng(seed)
    decks = {(v, s): SignedSockets(clones, degree) for v in range(60) for s in range(2)}
    ids = {}
    masks = {}
    def endpoint(j, slot):
        assigned = ids.setdefault(j, {})
        if slot not in assigned:
            block = j//copies
            sign, site = frames[block][slot], orders[block][slot]
            assigned[slot] = site*clones+decks[site, sign].draw(rng)
        return assigned[slot]
    def equation(j):
        if j not in masks:
            slots = marked_slots(j)
            frame = frames[j//copies]
            mask = sum(1 << endpoint(j, v) for v in slots)
            masks[j] = mask, 1 ^ (sum(frame[v] for v in slots) % 2)
        return masks[j]

    words = [rng.getrandbits(n)]
    previous = set()
    updates = []
    for iteration in range(steps):
        openings = set(open_positions(pivots, PENALTY, rng))
        reused = sum(j in masks for j in openings)
        keep = []
        new = overlap = 0
        for j in sorted(openings):
            mask, target = equation(j)
            if (mask & words[-1]).bit_count() % 2 == target:
                keep.append((j, mask))
                if iteration and (mask & words[-2]).bit_count() % 2 != target:
                    new += 1
                    overlap += j in previous
        rank = len(LeaveOneOut(keep).basis)
        random_word = rng.getrandbits(n)
        correction = linear_solve((mask, ((words[-1] ^ random_word) & mask).bit_count() % 2)
                                  for _, mask in keep)
        after = random_word ^ correction
        assert all((mask & (after ^ words[-1])).bit_count() % 2 == 0 for _, mask in keep)
        dist = (after ^ words[-1]).bit_count()
        updates.append((len(openings), len(keep), rank, new, overlap, min(dist, n-dist), reused))
        words.append(after)
        previous = openings

    observed = words[1], words[-1]
    totals = [0]*4
    examples = [[], []]
    used = Counter(j//copies for j in ids)
    for j in sorted(ids):
        frame = frames[j//copies]
        names = [endpoint(j, v) for v in range(60)]
        assert masks[j][0] == sum(1 << names[v] for v in marked_slots(j))
        for k, word in enumerate(observed):
            bits = [((word >> i) & 1) ^ s for i, s in zip(names, frame)]
            for b in range(2):
                fails = [(bits[v] == bits[v+1] == b) for v in range(0, 60, 2)]
                totals[2*k+b] += min(sum(fails[:15]), sum(fails[15:]))
            if len(examples[k]) < 4:
                examples[k].append((j, names, frame, bits))
    stocks = {}
    for key, deck in decks.items():
        v, _ = key
        counts = np.zeros(4, dtype=np.int64)
        for i in range(clones):
            name = v*clones+i
            code = sum(((word >> name) & 1) << k for k, word in enumerate(observed))
            counts[code] += deck.per_clone-deck.drawn[i]
        stocks[key] = counts
    for block, frame in enumerate(frames):
        def split(slot, sizes, keys):
            sign = frame[slot]
            return conditional_split(sizes, stocks[orders[block][slot], sign], 3*sign, hist_rng)
        bulk = four_native_scores(copies-used[block], split)
        totals = [x+y for x, y in zip(totals, bulk)]
    assert all(stock.sum() == 0 for stock in stocks.values())
    private = 0
    for batch in examples:
        private += scored_private(batch)
        private += scored_private([(j, sites, signs, [1-b for b in bits]) for j, sites, signs, bits in batch])
    return pivots, n, updates, totals, private


def literal_joint_histogram():
    rng = np.random.default_rng(17682)
    number = 8191
    fields = rng.integers(4, size=(60, number))
    per_word = np.zeros((8, number), dtype=np.int64)
    powers = np.array([16**j for j in range(8)], dtype=np.int64)
    def split(slot, sizes, keys):
        old = np.searchsorted(keys, powers @ per_word)
        where = (fields[slot-1], old) if slot % 2 else (old,)
        totals = np.zeros_like(sizes)
        np.add.at(totals, where, 1)
        assert np.array_equal(totals, sizes)
        parts = np.zeros((4, *sizes.shape), dtype=np.int64)
        np.add.at(parts, (fields[slot], *where), 1)
        if slot % 2:
            bank = int(slot >= 30)
            for k in range(2):
                a, b = (fields[slot-1] >> k) & 1, (fields[slot] >> k) & 1
                per_word[4*k+bank] += (1-a)*(1-b)
                per_word[4*k+2+bank] += a*b
        return parts
    observed = four_native_scores(number, split)
    literal = []
    for k in range(2):
        bits = ((fields >> k) & 1).reshape(30, 2, number)
        for b in range(2):
            fails = np.all(bits == b, axis=1)
            literal.append(int(np.minimum(fails[:15].sum(axis=0), fails[15:].sum(axis=0)).sum()))
    assert observed == literal
    return number, observed


if __name__ == '__main__':
    print('Four native scores on literal records', literal_joint_histogram(), flush=True)
    for noise, seed, steps in ((0, 2650, 2), (1, 2645, 2), (0, 2645, 2), (1, 2645, 16)):
        result = simulate(noise, seed, steps=steps)
        pivots, _, updates, scores, _ = result
        assert updates[1][3] > 0
        if seed == 2650:
            assert 16*min(scores[:2]) >= 45*pivots > 16*min(scores[2:])
        if noise and steps == 2:
            assert 16*min(scores) >= 45*pivots
        if steps == 16:
            assert sum(update[-1] for update in updates) > 0
        print('Same-layout updates with both orientations at the first and last', noise, seed, steps, result,
              flush=True)
