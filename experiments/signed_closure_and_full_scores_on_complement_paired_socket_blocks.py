"""Expose a signed socket matching at queried marks and count every remaining 15+15 loss."""

from collections import Counter
from random import Random

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_signed_closure_on_the_actual_regular_socket_lift import LeaveOneOut
from css_regular_recognition import linear_solve
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions


class SignedSockets:
    """A random permutation of the labelled right sockets, exposed only at requested positions."""

    def __init__(self, clones, degree):
        self.left = clones*degree//2
        self.per_clone = degree//2
        self.swapped = {}
        self.drawn = Counter()

    def draw(self, rng):
        j = rng.randrange(self.left)
        self.left -= 1
        selected = self.swapped.get(j, j)
        last = self.swapped.pop(self.left, self.left)
        if j < self.left:
            self.swapped[j] = last
        clone = selected//self.per_clone
        self.drawn[clone] += 1
        return clone

    def remaining_ones(self, word):
        used = sum(count for i, count in self.drawn.items() if (word >> i) & 1)
        return self.per_clone*word.bit_count()-used


def literal_frames(copies_of_star, dirty):
    frames = []
    for j in range(copies_of_star):
        frame = [(v % 2 if v < 30 else int(j < dirty and v % 2 == 0)) for v in range(60)]
        frames.extend((frame, [1-b for b in frame]))
    return frames


def marked_slots(address):
    p, q = divmod(address % 225, 15)
    return (2*p, 2*p+1, 30+2*q, 31+2*q)


def bulk_score(address_counts, draw_ones):
    """Sample the two complete scored totals from uniform conditional bit columns.

    Each address bucket records its two failure counts and tagged literal xor.
    draw_ones splits a bit column among these buckets at its exact socket quota.
    """
    sizes = np.zeros((225, 1, 1, 2), dtype=np.int64)
    sizes[:, 0, 0, 0] = address_counts
    address = np.arange(225)
    for pair in range(30):
        positive = pair < 15
        tagged = address//15 == pair if positive else address % 15 == pair-15
        first = draw_ones(2*pair, sizes)
        first_parts = np.stack((sizes-first, first))
        second = draw_ones(2*pair+1, first_parts)
        new = np.zeros((225, sizes.shape[1]+positive, sizes.shape[2]+(not positive), 2),
                       dtype=np.int64)
        no_loss = new[:, :sizes.shape[1], :sizes.shape[2], :]
        loss = new[:, 1:, :, :] if positive else new[:, :, 1:, :]
        loss += first_parts[0]-second[0]
        no_loss += second[1]
        mixed = second[0]+first_parts[1]-second[1]
        no_loss[~tagged] += mixed[~tagged]
        no_loss[tagged] += mixed[tagged, ..., ::-1]
        sizes = new
    assert sizes.sum() == sum(address_counts)
    minima = np.minimum(np.arange(16)[:, None], np.arange(16)[None, :])
    return int(sizes[..., 0].sum()), int((sizes.sum(axis=(0, 3))*minima).sum())


def bulk_native_orientations(number, draw_ones, *, initial=None, pairs=range(30)):
    """Jointly count the optimized loss of a word and its global complement."""
    sizes = np.full((1, 1, 1, 1), number, dtype=np.int64) if initial is None else initial
    for pair in pairs:
        bank = 0 if pair < 15 else 2
        first = draw_ones(2*pair, sizes)
        parts = np.stack((sizes-first, first))
        second = draw_ones(2*pair+1, parts)
        next_shape = list(sizes.shape)
        next_shape[bank] += 1
        next_shape[bank+1] += 1
        next_sizes = np.zeros(next_shape, dtype=np.int64)
        region = [slice(n) for n in sizes.shape]
        next_sizes[tuple(region)] += second[0]+parts[1]-second[1]
        for index, counts in ((bank, parts[0]-second[0]), (bank+1, second[1])):
            shifted = list(region)
            shifted[index] = slice(1, sizes.shape[index]+1)
            next_sizes[tuple(shifted)] += counts
        sizes = next_sizes
    assert sizes.sum() == number
    minima = np.minimum(np.arange(16)[:, None], np.arange(16)[None, :])
    return tuple(int((sizes.sum(axis=axes)*minima).sum()) for axes in ((1, 3), (0, 2)))


def measured_frame(copies_of_star, dirty, seed, *, degree=DEGREE, probes=8192):
    signed = [list(enumerate(signs)) for signs in literal_frames(copies_of_star, dirty)]
    return measure_named_frames(signed, degree, seed, degree=degree, probes=probes)


def measure_named_frames(signed, copies, seed, *, degree=DEGREE, probes=8192, both_orientations=False):
    """Each block permutes the same sixty types and supplies its literal signs."""
    type_order = [[v for v, _ in frame] for frame in signed]
    frames = [[int(sign) for _, sign in frame] for frame in signed]
    blocks = len(frames)
    assert all(sorted(order) == list(range(60)) for order in type_order)
    assert blocks*copies % degree == 0
    assert all(sum(signs[order.index(v)] for order, signs in zip(type_order, frames))*2 == blocks
               for v in range(60))
    clones = blocks*copies//degree
    pivots = blocks*copies
    rng = Random(seed)
    histogram_rng = np.random.default_rng(seed)
    sockets = {(v, sign): SignedSockets(clones, degree) for v in range(60) for sign in range(2)}
    before = rng.getrandbits(60*clones)
    openings = set(open_positions(pivots, PENALTY, rng))
    queries = set(rng.sample(range(pivots), min(probes, pivots)))
    names = {}
    masks = {}
    retained = []
    for address in sorted(openings | queries):
        block = address//copies
        frame, order = frames[block], type_order[block]
        ids = {v: order[v]*clones+sockets[order[v], frame[v]].draw(rng) for v in marked_slots(address)}
        mask = sum(1 << i for i in ids.values())
        rhs = 1 ^ (sum(frame[v] for v in ids) % 2)
        if address in openings and (mask & before).bit_count() % 2 == rhs:
            retained.append((address, mask))
        names[address] = ids
        masks[address] = mask, rhs
    basis = LeaveOneOut(retained)
    counts = Counter()
    for addr in queries:
        mask, rhs = masks[addr]
        bad = (mask & before).bit_count() % 2 ^ rhs
        counts[bad, basis.forced(addr, mask)] += 1
    fresh = rng.getrandbits(60*clones)
    correct = linear_solve((m, (m & (before ^ fresh)).bit_count() % 2) for _, m in retained)
    after = fresh ^ correct
    wrong = loss = reverse_loss = 0
    bulk = []
    start = 0
    for _ in frames:
        bulk.append(np.array([copies//225+int((j-start) % 225 < copies % 225) for j in range(225)]))
        start = (start+copies) % 225
    literal_examples = []
    for address, ids in names.items():
        block = address//copies
        frame = frames[block]
        order = type_order[block]
        bulk[block][address % 225] -= 1
        tags = marked_slots(address)
        values = []
        for v in range(60):
            if v not in ids:
                ids[v] = order[v]*clones+sockets[order[v], frame[v]].draw(rng)
            values.append(((after >> ids[v]) & 1) ^ frame[v])
        false_pairs = [int(not (values[j] or values[j+1])) for j in range(0, 60, 2)]
        wrong += 1 ^ (sum(values[v] for v in tags) % 2)
        loss += min(sum(false_pairs[:15]), sum(false_pairs[15:]))
        if both_orientations:
            true_pairs = [values[j]*values[j+1] for j in range(0, 60, 2)]
            reverse_loss += min(sum(true_pairs[:15]), sum(true_pairs[15:]))
        if len(literal_examples) < 4:
            literal_examples.append((address, tuple(ids[v] for v in range(60)), frame, values))

    partial = wrong, loss
    mask = (1 << clones)-1
    stock = {key: [s.remaining_ones((after >> (key[0]*clones)) & mask), s.left]
             for key, s in sockets.items()}
    for block, frame in enumerate(frames):
        def draw_ones(v, cells):
            key = type_order[block][v], frame[v]
            ones, total = stock[key]
            size = int(cells.sum())
            if size == 0:
                return np.zeros_like(cells)
            raw = (ones if size == total else
                   int(histogram_rng.hypergeometric(ones, total-ones, size)))
            stock[key] = [ones-raw, total-size]
            truths = size-raw if frame[v] else raw
            if truths in (0, size):
                return cells.copy() if truths else np.zeros_like(cells)
            chosen = histogram_rng.multivariate_hypergeometric(
                cells.ravel(), truths, method='marginals')
            return chosen.reshape(cells.shape)
        if both_orientations:
            score, opposite = bulk_native_orientations(int(bulk[block].sum()), draw_ones)
            reverse_loss += opposite
        else:
            w, score = bulk_score(bulk[block], draw_ones)
            wrong += w
        loss += score
    assert all(s == [0, 0] for s in stock.values())
    result = {'pivots': pivots, 'exteriors': 60*clones, 'opportunities': len(openings),
              'retained': len(retained), 'rank': len(basis.basis), 'closure': dict(counts),
              'examples': literal_examples}
    if both_orientations:
        result['native_orientations'] = loss, reverse_loss
    else:
        result.update(partial=partial, full=(wrong, loss))
    return result
