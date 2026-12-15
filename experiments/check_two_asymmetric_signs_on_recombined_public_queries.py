"""Signed history checks for the geometric cost with correlated memory."""
from collections import Counter
from itertools import product
from math import asin, cos, exp, sqrt

import numpy as np

from check_late_queries_with_an_abrupt_measured_stop import physical
from prefix_energy_of_a_recombined_late_query import norms, read, schedule, score
from two_asymmetric_signs_with_one_retained_state import balance, blank


def grid():
    # The answer at the uniform site is the only shared sign. Each
    # reader sees its own coordinate and just one neighbouring sign.
    bins = {s: Counter() for s in (-1, 1)}
    majority = duplicate = 0
    for y in product((-1, 1), repeat=8):
        for p in range(8):
            views = tuple((p >> j & 1, y[p ^ (1 << j)]) for j in range(3))
            bins[y[p]][views] += 1
            good = [i == 0 or t == y[p] for i, t in views]
            majority += sum(good) >= 2
            duplicate += good[0]
    for values in bins.values():
        assert len(values) == 64 and set(values.values()) == {16}
    assert majority == 1728 and duplicate == 1536
    print("grid", majority, duplicate, 2048)


def rotations(d, y):
    h, beta = 128, .2
    for reverse in (False, True):
        labels = y*(-1)**reverse
        phase, ops = schedule(d, h, beta, reverse=reverse)
        for advice in (False, True):
            angle = asin(beta)/(2*h)*advice
            a = -angle*(labels < 0)
            psi = np.column_stack((np.cos(a), np.sin(a)))
            p, history = read(psi, phase, ops)
            w = norms(history)
            u, v = [np.mean(w[labels == i]) for i in (-1, 1)]
            e = (1-cos(angle))/2
            info = -(e*np.log2(e)+(1-e)*np.log2(1-e)) if e else 0
            bias = np.mean(labels*score(p, beta))
            print("rotation", reverse, advice, bias, u, v, sqrt(u*v), info)
            assert bias >= beta-1.e-12 and abs(v-6.943992) < 1.e-6
            assert abs(u-(.000316758 if advice else .000633515)) < 1.e-9
            assert 0 <= info < 4.e-6


def trial(d, y, reverse):
    labels = y*(-1)**reverse
    phase, ops = schedule(d, 2, 1., reverse=reverse)
    # One more of the actual first-arm queries leaves the output
    # probabilities unchanged but changes the Gram matrix on equal signs.
    phase = np.column_stack((phase, d[:, 0]))
    ops = np.concatenate((ops, np.eye(2)[None]))
    angle = (1+2*(labels > 0))*d[:, 2]/10000
    psi = np.column_stack((np.cos(angle), np.sin(angle)))
    terminal, hist = read(psi, phase, ops)
    assert np.all(terminal[labels == -1, 1]**2 < exp(-16))
    assert np.all(terminal[labels == 1, 0]**2 < exp(-16))
    U, t, b, loss = balance(psi, terminal, hist, phase, labels, 1/1024)
    assert loss[0] > 1 and loss[1] > .0001
    p, budget = blank(psi, phase, labels, U, t, b, 4096)
    print("conversion", reverse, loss, p.min(), budget.mean(), norms(b).mean())
    assert p.min() > .9 and budget.mean() < 1/256


def main():
    grid()
    _, y, raw = physical()
    d = np.array([[(-1)**z[0, j, 0, a] for j in (0, 1) for a in (4, 5)]
                  for z in raw], dtype=int)
    assert np.array_equal(d.prod(axis=1), y)
    rotations(d, y)
    for reverse in (False, True):
        trial(d, y, reverse)


if __name__ == "__main__":
    main()
