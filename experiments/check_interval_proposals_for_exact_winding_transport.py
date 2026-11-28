"""Check parent geometry, interval likelihoods and exact native draws."""

from fractions import Fraction as F
from itertools import product
from random import Random
from types import SimpleNamespace

from check_affine_xor_path_evidence import direct_loss
from check_exact_winding_transport import native_model
from clipped_winding_repairs_on_the_cold_torus import axis_distance
from exact_transport_of_four_row_winding_records import columns
from interval_proposals_for_exact_winding_transport import (
    DIVISOR, FAST, IntervalWindingEditor, interval_probe, parent_and_interval,
)
from near_double_width_winding_transport import COLD, excess
from replica_exchange_on_four_row_winding_records import pinned
from straight_walls_on_the_cold_torus import column_defects
from transporting_all_speed_three_winding_records import HEIGHTS


class Tape:
    def __init__(self, values, height=None):
        self.values = iter(values)
        self.height = height

    def randrange(self, stop):
        x = next(self.values)
        assert 0 <= x < stop
        return x

    def choice(self, items):
        assert self.height in items
        return self.height


def controls():
    rng = Random(44012)
    total = labels = 0
    for w in (3, 4, 64, 160, 257, 1024, 4096):
        words = ([columns(i, w) for i in range(0, 1 << (4*w), 2)] if w <= 4 else
                 [pinned(tuple(rng.randrange(16) for _ in range(w))) for _ in range(60)])
        for hold, corruption in product((1, 2, 4), (0, 1, 7, 17)):
            z = 0
            word = []
            for j in range(w):
                word.append(rng.randrange(16) if corruption and j % corruption == 1 else HEIGHTS[z])
                if (j+1) % hold == 0:
                    z = (z+rng.choice((3, -3))) % 8
            words.append(pinned(word))
        for x in words:
            for s in (0, 1):
                old = excess(x, s)
                if 2*old <= w:
                    continue
                parent, label = parent_and_interval(x, s)
                drop = old-excess(parent, 1-s)
                assert 760*drop >= w and DIVISOR*(axis_distance(x, parent)-41) <= (2*DIVISOR+1)*w
                if label is None:
                    assert 5*drop >= w
                else:
                    assert s == 1
                    height, start, length, offset = label
                    desired = [x[(start+j) % w] for j in range(length)]
                    child, p = interval_probe(parent, label, Tape(desired))
                    assert child == x and p > 0
                    p /= 16*w*(w+1)
                    assert 8*(1+COLD)**(4*w)*COLD**drop <= p/4
                    labels += 1
                total += 1
    return total, labels


def streamed_partition(w, sector):
    # Cancel the same common 2^(2048w) scale in both excess-normalized traces.
    shifts = [[256*(8-column_defects(x, sector).bit_count()+sector-(x^y).bit_count())
               for y in range(16)] for x in range(16)]
    total = 0
    for root in range(0, 16, 2):
        v = [int(i == root) for i in range(16)]
        for _ in range(w):
            v = [sum(b << s for b, s in zip(v, row)) for row in shifts]
        total += v[root]
    return total


def exact_incoming():
    w = 248
    x = tuple(HEIGHTS[(3*j) % 8] for j in range(w))
    parent, label = parent_and_interval(x, 1)
    assert label is not None
    g, start, length, offset = label
    values = [1, start, length, offset//15, *(x[(start+j) % w] for j in range(length)), 0]
    editor = SimpleNamespace(width=w, atoms=1 << (4*w-1),
                             partition=tuple(streamed_partition(w, s) for s in (0, 1)))
    assert IntervalWindingEditor.try_child(editor, parent, 0, Tape(values, g)) == x
    for n in range(9):
        seq = iter([x]*n+[None])
        mock = SimpleNamespace(try_child=lambda cols, sector, rng: next(seq))
        assert IntervalWindingEditor.incoming(mock, parent, 0, Random(12)) == (x if n % 2 else None)
    for prev, pair in FAST.items():
        counts = [0]*16
        for coin in range(8192):
            x = coin if coin < 16 else pair[(coin-16)//4088]
            counts[x] += 1
        assert all(counts[v] == (4089 if v in pair else 1) for v in range(16))
    return w, 9, 65536


def native():
    rng = Random(2033)
    draws = 0
    for w in (4, 8, 16, 24):
        editor = IntervalWindingEditor(w)
        clauses, model = native_model(w)
        for _ in range(12):
            y, x, full = editor.draw_native(model, rng)
            assert DIVISOR*(axis_distance(y, x)-41) <= (2*DIVISOR+1)*w
            assert direct_loss(clauses, full) == 9*w+excess(x, 1)
            draws += 1
    return draws


if __name__ == "__main__":
    q, b = F(257, 256), F(DIVISOR+1, DIVISOR)
    assert F(1024, 511)**256 < 2**257
    assert F(384, DIVISOR)-q*b/3 > F(1, 550)
    assert 1-2*b/3 > F(1, 4) and 16 > 13+q/3
    assert (1+COLD)**400000 < 2
    print("verified parents and interval likelihoods", controls(), flush=True)
    print("cold incoming width, alternating recursions and branch coins", exact_incoming(), flush=True)
    print("complete native draws", native())
