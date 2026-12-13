"""Two independent syndrome controls with one protected marker and one pad shift.

Use the two exact printed examples from the copied-normalization comparison.
All positions, including the optional second lifting pair, are zero-based.
"""

from fractions import Fraction as F
from itertools import product

import numpy as np

from check_two_free_syndrome_rows_under_a_spare_column_shift import (
    fixture, obligations, rows_of, syndrome,
)


def route(rows, first, start, sockets):
    """Permute only external tap sockets. One free row feeds each pair of totals."""
    for j, (left, right) in enumerate(sockets):
        a = first + 5*j
        r = start + 4*j
        assert rows[r:r+4].tolist() == [
            [a, a+3, a+4], [a+1, a+3, a+4], [a+2, a+3, a+4], [a, a+1, a+2]]
        for tap, slot in ((a+1, left), (a+2, right)):
            i, = np.argwhere(rows[:start] == tap)
            source = tuple(i)
            assert slot[0] < start and rows[slot] >= first
            rows[slot], rows[source] = rows[source], rows[slot]
        assert (rows[left], rows[right]) == (a+1, a+2)


def regular(rows):
    assert rows.shape == (len(rows), 3)
    assert np.all(np.diff(np.sort(rows, axis=1), axis=1) > 0)
    assert np.bincount(rows.ravel(), minlength=len(rows)).tolist() == [3]*len(rows)


def rhs_masks(rows, pad, left, right):
    single = np.zeros(len(rows), dtype=np.uint8)
    single[pad] = 1
    shift = syndrome(rows, single)
    assert sum(shift) == 3 and not (shift[left] or shift[right])
    rhs = [int(i == left) + 2*int(i == right) + 4*bit for i, bit in enumerate(shift)]
    return single, rhs


def audit_pairs(rows, starts):
    """Each spare u,v flip has two identical columns and disjoint support."""
    indices = np.array(starts)
    uses = np.argsort(rows.ravel()).reshape(-1, 3)//3
    assert np.array_equal(np.sort(uses[indices+3], axis=1),
                          np.sort(uses[indices+4], axis=1))
    return indices + 3, indices + 4


def check(yes, beta):
    m, odd, active = fixture(yes, beta)
    n, half = m.size, m.c.unpadded
    rows = rows_of(m)
    a = 2*half
    exposed, = np.flatnonzero((rows == [a, a+3, a+4]).all(1))
    left, right = m.ones
    assert (left, right) == (14, 398)
    route(rows, a, exposed, [((left, 1), (right, 1))])
    regular(rows)

    normalized = np.frombuffer(m.lift(active), dtype=np.uint8).copy()
    before = int(normalized.sum())
    normalized[[a+1, a+2, a+3]] = 1
    assert int(normalized.sum()) == before + 3 and normalized[m.marker] == beta
    assert np.flatnonzero(syndrome(rows, normalized)).tolist() == [exposed]
    kernel = np.frombuffer(m.lift(odd), dtype=np.uint8)
    assert kernel[m.marker] and not any(syndrome(rows, kernel))
    radius = 2*m.t

    # Without the exchange, one block alone has an underpriced marked direction.
    double = np.vstack((rows, rows+n))
    cheap = np.concatenate((kernel, np.zeros_like(kernel)))
    assert not any(syndrome(double, cheap))
    assert radius < int(cheap.sum()) <= 2*radius
    keep, move = np.flatnonzero((rows[:, 0] == m.marker) &
                                (rows[:, 1] == m.marker+half))
    assert (rows[[keep, move], 2] >= a).all()
    double[move, 1], double[move+n, 1] = double[move+n, 1], double[move, 1]
    regular(double)
    assert sum(syndrome(double, cheap)) == 2
    full = np.tile(kernel, 2)
    assert not any(syndrome(double, full)) and int(full.sum()) > 2*radius

    single, rhs = rhs_masks(double, m.finish, exposed, n+exposed)
    rank, tests = obligations(double, rhs)
    assert not tests and rank == 2*n - 2*m.groups - 1
    u, v = audit_pairs(double, [i+offset for offset in (0, n)
                               for i in range(a, m.fixed, 5)])
    assert not full[u].any() and not full[v].any()
    # These pairs and full span the kernel by rank and the marked bit.
    costs = []
    for g in range(8):
        target = bytearray((g & mask).bit_count() % 2 for mask in rhs)
        weights = []
        for marker in (0, 1):
            blocks = [(normalized*q) ^ (kernel*((q*beta) ^ marker))
                      for q in (g & 1, (g >> 1) & 1)]
            word = np.concatenate(blocks) ^ (single*(g >> 2))
            assert word[m.marker] == marker and syndrome(double, word) == target
            # Each free flip is 00 -> 11 or 10 -> 01. Neither reduces the cost.
            assert not word[v].any()
            assert int(word[u].sum()) == (g & 3).bit_count()
            weights.append(int(word.sum()))
        costs.append(min(weights))
    assert costs[4:] == [w+1 for w in costs[:4]]
    assert costs[:4] == ([0, 9503, 9503, 19006] if not yes else
                         [0, 9643, 9643, 3866] if beta else [0, 1931, 1931, 3862])
    support = [g for g in range(4) if max(costs[g], costs[g+4]) <= radius]
    assert support == ([0] if not yes else [0, 3] if beta else [0, 1, 2, 3])
    print("YES, orientation, rows, rank, radius, free rows, marked distance, costs, support",
          yes, beta, 2*n, rank, radius, int(exposed), int(exposed+n),
          int(full.sum()), costs, support)


def variation(p, q):
    return sum(abs(a-b) for a, b in zip(p, q, strict=True))/2


def error_check():
    point = [F(1), 0, 0, 0]
    half = [F(1, 2), 0, 0, F(1, 2)]
    uniform = [F(1, 4)]*4
    for law, price in ((half, F(1, 4)), (uniform, F(3, 8))):
        mid = [(x+y)/2 for x, y in zip(point, law, strict=True)]
        assert variation(point, law) == 2*price
        assert variation(point, mid) == variation(law, mid) == price
    for a, b, c, u, v, q in product(range(2), repeat=6):
        tests = (a ^ u ^ v, b ^ u ^ v, c ^ u ^ v, a ^ b ^ c)
        assert (tests == (q, 0, 0, 0)) == ((a, b, c, u ^ v) == (0, q, q, q))


if __name__ == "__main__":
    error_check()
    for present, sign in product((False, True), (0, 1)):
        check(present, sign)
