"""Compare the Walsh sum, literal witnesses, aligned elimination and spanning-tree trials."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random
from unittest.mock import patch

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from learning_quaternary_witness_codes import _native_lift
from parity_scores_at_five_row_junctions import thermal_table
from recovering_quaternary_addition_from_signed_packets import DIGITS, opposite, signed_packet
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, edge_frames
from single_order_quaternary_witnesses import DirectPacket


def make_rows(edges, crossed, rng, *, general=False, roles=None):
    m = len(edges)
    size = 1+max(v for e in edges for v in e)
    regs = tuple((2*i+1, 2*i+2) for i in range(m))
    frames = {}
    permutations4 = tuple(permutations(DIGITS))
    for i, (v,w) in enumerate(edges):
        left = rng.choice(permutations4) if general else DIGITS
        if general:
            right = rng.choice([p for p in permutations4 if (opposite(left) != opposite(p)) == (i in crossed)])
        else:
            right = (0,2,1,3) if i in crossed else DIGITS
        frames[v,i], frames[w,i] = left, right
    rows = []
    last = 2*m
    for v in range(size):
        ports = [e for e in range(m) if v in edges[e]]
        rng.shuffle(ports)
        if roles is not None:
            ports.remove(roles[v])
            ports.append(roles[v])
        orders = tuple(frames[v,e] for e in ports)
        if general:
            (_, printed), last = signed_packet(regs, ports, orders, last)
        else:
            printed = DirectPacket(tuple(ports), tuple(f != DIGITS for f in orders)).rows(m, v)
        rows.extend(tuple(rng.sample(row, 3)) for row in printed)
    rng.shuffle(rows)
    return tuple(rows)


def cycle_matching(n):
    return [(i,(i+1)%n) for i in range(n)]+[(i,i+n//2) for i in range(n//2)]


def split_circulant(n):
    base = [(i, (i+j)%n) for i in range(n) for j in (1,2)]
    used = Counter()
    edges = []
    for u,v in base:
        edges.append((2*u+used[u]//2, 2*v+used[v]//2))
        used[u] += 1
        used[v] += 1
    edges.extend((2*i, 2*i+1) for i in range(n))
    return edges, set(range(2*n))


def kernel_tests():
    counts = Counter()
    for left, right in product(permutations(DIGITS), repeat=2):
        crossed, (s,b), (t,c) = edge_frames(left, right)
        assert crossed == (opposite(left) != opposite(right))
        for x in DIGITS:
            y = s*(left[x]-b) % 4
            swap = (0,2,1,3)[y] if crossed else y
            assert right[x] == (t*swap+c) % 4
        counts[crossed] += 1
    return dict(counts)


def finite_laws():
    rng = Random(131)
    trials = atoms = native_scores = extinct = negative = positive = 0
    graphs = [list(combinations(range(4),2)), cycle_matching(6),
              [(i, 3+j) for i,j in product(range(3), repeat=2)], cycle_matching(8)]
    for edges in graphs:
        for general, index in product((False, True), range(12)):
            cross = {e for e in range(len(edges)) if index < 7 or (index < 11 and rng.randrange(2))}
            rows = make_rows(edges, cross, rng, general=general)
            law = ClosedQuaternaryLaw(rows)
            assert len(law.crossed) == len(cross)
            words = set()
            for digits in product(DIGITS, repeat=len(law.chords)):
                values = law.tree_trial(digits)
                trials += 1
                if values is not None:
                    named = law.named_word(values)
                    assert named not in words
                    words.add(named)
            assert len(words) == law.forest_count()
            assert {law.named_word(law.forest_unrank(i)) for i in range(len(words))} == words
            if len(cross) == len(edges):
                correction = law.signed_independent_sum()
                assert len(words) == (1 << law.n)+correction
                assert correction**6 * 64**law.n <= 53**law.n * (1 << (6*law.n))
                negative += correction < 0
                positive += correction > 0
            masks = literal_masks(rows)
            assert all(not loss(masks, word) for word in words)
            atoms += len(words)
            if words:
                assert law.draw(rng) in words
            else:
                extinct += 1
            if index == 0 and not general:
                # Complete actual five-row zero-loss words for both anchor values at both printers.
                for decorated in (False, True):
                    anchor, _, blocks = print_native(rows, decorated)
                    native = literal_masks(r for block in blocks for r in block)
                    for word, root in product(sorted(words)[:6], (0,1)):
                        full = _native_lift(blocks, rows, word, anchor, root, decorated)
                        assert not loss(native, full)
                        native_scores += len(native)
                with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
                           side_effect=lambda n, r, k, d, **kw: (n,r,k,d)):
                    width, received, retained, draw = law.physical_sampler(2)
                    assert width == law.names and received == rows and retained == 2 and draw(rng) in words
    assert negative and positive and extinct
    return trials, atoms, native_scores, extinct, negative, positive


def persistent_aligned_counts():
    # Orient the cycle consistently and the matching from the first shore to the second.
    # At each vertex the minority direction is the modular output. Its row sign cancels
    # all aligned incidences after the independent vertex gauges.
    rng = Random(287)
    data = []
    for n in (4, 8, 32, 96):
        edges = cycle_matching(n)
        roles = []
        for v in range(n):
            plus = [i for i,e in enumerate(edges) if e[0] == v]
            minus = [i for i,e in enumerate(edges) if e[1] == v]
            roles.append((plus if len(plus) == 1 else minus)[0])
        for cross, multiple in ((set(),4), ({0},2)):
            rows = make_rows(edges, cross, rng, roles=roles)
            law = ClosedQuaternaryLaw(rows)
            assert len(law.roots) == 1 and law.forest_count() == multiple << n
            assert law.count_interval(F(1,10)) == (multiple << n,)*2
            assert not loss(literal_masks(rows), law.draw(rng))
        data.append(n)
    return data


def native_fiber_ratios():
    edges = list(combinations(range(4), 2))
    rows = make_rows(edges, set(range(6)), Random(31))
    law = ClosedQuaternaryLaw(rows)
    words = [law.named_word(law.forest_unrank(i)) for i in range(law.forest_count())]
    assert len(words) == 17
    ratios = []
    for decorated in (False, True):
        zero = [2*int(w) for w in thermal_table(decorated, F(0))]
        masses = [prod(zero[sum(((word >> (abs(v)-1))&1) ^ (v < 0) for v in row)] for row in rows)
                  for word in words]
        ratios.append((len(set(masses)), F(max(masses), min(masses))))
    assert ratios == [(7, F(1048576,13689)), (2, F(4096,81))]
    return ratios


def growing_intervals():
    rng = Random(742)
    outcomes = []
    for edges, cross in ((cycle_matching(192), set(range(288))),
                         (cycle_matching(192), set(range(1,288))), split_circulant(64)):
        law = ClosedQuaternaryLaw(make_rows(edges, cross, rng))
        lo, hi = law.count_interval(F(1,2))
        assert 0 < lo < hi <= F(3,2)*lo and lo < 1 << law.n < hi
        assert law.suffix_counts is None
        assert not loss(literal_masks(law.rows), law.draw(rng))
        outcomes.append((law.n, len(law.roots), len(cross), len(law.error_bounds)))
    return outcomes


if __name__ == "__main__":
    print("aligned and crossed pairs of four-digit frames", kernel_tests(), flush=True)
    print("tree assignments, distinct named atoms, native scores, empty fibers, Walsh signs",
          finite_laws(), flush=True)
    print("persistent exact factors four and two through packet sizes", persistent_aligned_counts(), flush=True)
    print("distinct perfect native fiber sizes and their maximum/minimum", native_fiber_ratios(), flush=True)
    print("growing certified intervals and uniform words", growing_intervals(), flush=True)
