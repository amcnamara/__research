"""Certify old-bit identification, count all forced marks and score a folded-prefix sweep."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift, common_types
from check_noisy_typed_sweep_and_numbered_scores import scored_private
from check_signed_closure_on_the_actual_regular_socket_lift import LeaveOneOut, reduced_log
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import (
    bulk_native_orientations, marked_slots, measure_named_frames)


def constants():
    epsilon = F(1, 10000)
    rate = F(1205, 1000)
    tilt = F(288, 1000)
    worst = F(-1)
    for i in range(20000):
        left, right = F(i, 40000), F(i+1, 40000)
        entropy = -right*reduced_log(right)[0]-(1-right)*reduced_log(1-right)[0]
        q = min(F(1), (1+(1-2*left)**4+min(1-2*left, 2*right+epsilon)**4)/2)
        worst = max(worst, entropy+rate*reduced_log(q)[1]+tilt*right)
    minority = (worst+4*epsilon**4*F(DEGREE, 60))/tilt
    assert minority < F(401, 10000)
    assert F(1208, 1000) < (1-PENALTY)*DEGREE/120
    assert F(1208, 1000)*(1-epsilon**4) > F(1206, 1000)
    assert F(401, 10000)/(1-epsilon) < F(402, 10000)
    small = F(1, 1000)
    assert F(32, 1000)**2 > small
    charge = F(24, 1000)+8*F(402, 10000)/(1-F(32, 1000))
    assert charge < F(357, 1000)
    assert (1-epsilon)*small/2 > epsilon
    # Full-word Hoeffding union and conditional fair-fill comparison.
    assert 2*F(26, 10000)**2*DEGREE/60 > reduced_log(F(2))[1]
    floor = (1-F(36, 100))/2-F(26, 10000)
    mean = F(1, 2)-(F(36, 100)/2+4*epsilon+2*epsilon+F(2, 1000))/2
    cb = F(85, 100)-4*(F(1, 2)-mean)
    assert floor > F(317, 1000) and mean > F(408, 1000) and cb > F(48, 100)
    return tuple(map(float, (minority, charge, floor, mean, cb)))


def doubled_types():
    assignments = [sum(1 << (2*i+b) for i, b in enumerate(bits))
                   for bits in product(range(2), repeat=4)]
    checks = Counter()
    # Bit i of the mask says whether old bit one is available at type i.
    # A second mask independently specifies the availability of old bit zero.
    for zeros in range(16):
        for ones in range(16):
            available = zeros | ones
            viable = sum((zeros >> i & 1) << (2*i) | (ones >> i & 1) << (2*i+1)
                         for i in range(4))
            for targets in ((0,), (1,), (0, 1)):
                rows = [r for r in assignments if r & viable == r
                        and (r & 0xaa).bit_count() % 2 in targets]
                kernel = [y for y in range(256) if all((r & y).bit_count() % 2 == 0 for r in rows)]
                for i in range(4):
                    pair = 3 << (2*i)
                    equal = all((pair & y).bit_count() % 2 == 0 for y in kernel)
                    assert equal == (len(targets) == 2 and available == 15 and viable & pair == pair)
                    checks['decisions'] += 1
                if viable == 255:
                    checks[len(targets), len(kernel)] += 1
    return dict(checks)


def quotient_signatures(basis, n):
    signatures = [1 << i for i in range(n)]
    for j in sorted(basis.basis, reverse=True):
        row = basis.basis[j][0]
        for i, value in enumerate(signatures):
            if value >> j & 1:
                signatures[i] ^= row
    return signatures


def modal_price():
    rng = Random(91823)
    cells = directions = 0
    for width in range(2, 8):
        for _ in range(120):
            labels = [rng.randrange(1 << width) for _ in range(rng.randrange(2, 25))]
            counts = Counter(labels)
            mass = F(max(counts.values()), len(labels))
            signed_second = F(0)
            delta = F(0)
            for y in range(1 << width):
                ones = sum((g & y).bit_count() % 2 for g in labels)
                imbalance = F(len(labels)-2*ones, len(labels))
                signed_second += imbalance**2/(1 << width)
                delta += min(ones, len(labels)-ones)*F(1, len(labels)*(1 << width))
                directions += 1
            assert signed_second == sum(F(k, len(labels))**2 for k in counts.values())
            assert (1-2*delta)**2 <= signed_second <= mass
            assert 1-mass <= 4*delta
            cells += 1
    return cells, directions


def full_forcing(seed):
    lift = FoldedLift(seed)
    rng = lift.rng
    hist_rng = np.random.default_rng(seed)
    old = rng.getrandbits(lift.names)
    opportunities = list(open_positions(lift.pivots, PENALTY, rng))
    exposed = [(j, *lift.equation(j, j % 225)) for j in opportunities]
    kept = [(j, mask) for j, mask, target in exposed if (old & mask).bit_count() % 2 == target]
    basis = LeaveOneOut(kept)
    labels = quotient_signatures(basis, lift.names)
    site_class = [2*g+((old >> i) & 1) for i, g in enumerate(labels)]
    classes = {}
    for key, deck in lift.decks.items():
        offset = lift.offsets[key[0]]
        stock = Counter()
        for i in range(lift.clones):
            stock[site_class[offset+i]] += deck.per_clone-deck.drawn[i]
        classes[key] = list(stock), np.array(list(stock.values()), dtype=np.int64)
    used = Counter((j//lift.copies, j % 225) for j in opportunities)
    totals = Counter()
    for j, mask, target in exposed:
        bad = target ^ ((old & mask).bit_count() % 2)
        totals[bad, basis.forced(j, mask)] += 1
    for block, frame in enumerate(lift.frames):
        start = block*lift.copies
        for address in range(225):
            number = lift.copies//225+int((address-start) % 225 < lift.copies % 225)-used[block, address]
            groups = {0: number}
            slots = marked_slots(address)
            for v in slots:
                values, stock = classes[abs(frame[v]), frame[v] < 0]
                next_groups = Counter()
                for partial, copies in groups.items():
                    draw = hist_rng.multivariate_hypergeometric(stock, copies, method='marginals')
                    stock -= draw
                    for val, count in zip(values, draw):
                        if count:
                            next_groups[partial ^ val] += int(count)
                groups = next_groups
            target = 1 ^ (sum(frame[v] < 0 for v in slots) % 2)
            for value, count in groups.items():
                totals[target ^ (value & 1), value >> 1 == 0] += count
    assert sum(totals.values()) == lift.pivots
    # Unmeasured sockets are the 56 slots outside each designated pair of rows.
    assert sum(int(stock.sum()) for _, stock in classes.values()) == 56*lift.pivots
    assert totals[1, True] > F(48, 100)*lift.pivots
    return lift.pivots, lift.names, len(kept), len(basis.basis), dict(totals)


def literal_both_orientations():
    rng = np.random.default_rng(91826)
    words = rng.integers(2, size=(60, 12453))
    costs = np.zeros((4, words.shape[1]), dtype=int)
    def read(slot, sizes):
        indices = tuple(costs)
        if slot % 2:
            indices = (words[slot-1], *indices)
        total = np.zeros_like(sizes)
        np.add.at(total, indices, 1)
        assert np.array_equal(total, sizes)
        ones = np.zeros_like(sizes)
        np.add.at(ones, indices, words[slot])
        if slot % 2:
            bank = 0 if slot < 30 else 2
            costs[bank] += (1-words[slot-1])*(1-words[slot])
            costs[bank+1] += words[slot-1]*words[slot]
        return ones
    counts = bulk_native_orientations(words.shape[1], read)
    for i in range(2):
        oracle = np.all(words.reshape(30, 2, -1) == i, axis=1)
        assert counts[i] == np.minimum(oracle[:15].sum(axis=0), oracle[15:].sum(axis=0)).sum()
    return words.shape[1], counts


def honest_perturbation():
    error = F(6, 25)
    marked = (1-(1-2*error)**4)/2
    inspected = 0
    for original in product(range(2), repeat=4):
        for target in range(2):
            mass = 0
            fails = 0
            for flips in product(range(2), repeat=4):
                probability = error**sum(flips)*(1-error)**(4-sum(flips))
                bits = [v ^ f for v, f in zip(original, flips)]
                mass += probability*((sum(bits) % 2) ^ target)
                fails += probability*(not any(bits[:2]))
                inspected += 1
            assert mass == (1-marked if sum(original) % 2 != target else marked)
            if any(original[:2]):
                assert fails <= error*(1-error)
    assert marked > F(463, 1000) and error*(1-error)/2 < F(92, 1000)
    return inspected, marked, error*(1-error)/2


def printed_folds():
    frames, names = common_types()
    index = {v: j for j, v in enumerate(names)}
    return [[(index[abs(v)], v < 0) for v in frame] for frame in frames]


def native_draw(seed):
    run = measure_named_frames(printed_folds(), 4*DEGREE, seed, both_orientations=True)
    examples = run.pop('examples')
    opposite = [(j, ids, signs, [1-b for b in truths]) for j, ids, signs, truths in examples]
    private = scored_private(examples)+scored_private(opposite)
    assert sum(run['closure'].values()) == 8192
    assert 16*min(run['native_orientations']) >= 45*run['pivots']
    return run, private


def native_batch():
    signed = printed_folds()
    passing = []
    marked = []
    private = 0
    for seed in range(2400, 2432):
        run = measure_named_frames(signed, 4*DEGREE, seed, probes=0)
        errors, loss = run['full']
        assert 1000*errors > 499*run['pivots']
        private += scored_private(run['examples'])
        marked.append(errors)
        if 16*loss < 45*run['pivots']:
            passing.append((seed, errors, loss))
    assert len(passing) == 14 and (2424, 28592306, 154850671) in passing
    return len(marked), len(passing), (min(marked), max(marked)), min(passing, key=lambda row: row[2]), private


if __name__ == '__main__':
    print('Minority, unmatched mass, all-word, mean and wrong-closure bounds', constants(), flush=True)
    print('Doubled availability and exact Walsh-price checks', doubled_types(), modal_price(), flush=True)
    print('All actual leave-one-out counts at the original degree', full_forcing(2191), flush=True)
    print('Literal losses in the joint orientation histogram', literal_both_orientations(), flush=True)
    print('Perturbations of a perfect ordinary word', honest_perturbation(), flush=True)
    print('Independent full native draw at the same degree', native_draw(2193), flush=True)
    print('Actual one-sweep passage outside the certified marked region', native_batch())
