"""Two exact sign-balanced printers with a common 60-site mask.

Aggregate the arc vectors by counts of 11 and 00 in three groups of
matched pairs. Keep all site outcomes. Include ordinary and dephased
controls in the corresponding two-dimensional character sectors.
"""

from collections import Counter, defaultdict
from itertools import product
from math import comb, pi, sqrt
from random import Random

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from which_record_survives_a_second_signed_sat_walk import HOT, COLD


PATTERNS = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))


def printed(decorated):
    stars = []
    for j, (a, b, c) in enumerate(PATTERNS * 17):
        signs = [a]*30+[b]*28+[c]*2
        stars.append((j, [(-1)**bit*i for i, bit in enumerate(signs, 1)]))
    rows = print_native(ordinary_rows(stars), decorated)[2]
    return transformed([r for packet in rows for r in packet], Random(555+decorated))[0]


def recover(hidden):
    rows, kind, mapping = recover_printed_junctions(hidden)
    links = defaultdict(dict)
    pivots = sorted({abs(p) for p, _, _ in rows})
    assert len(pivots) == 68
    for p, a, b in rows:
        for x, y in ((a, b), (b, a)):
            links[abs(x)][abs(p)] = (abs(y), int(x < 0), int(p < 0))
    assert len(links) == 60
    groups = defaultdict(list)
    gauge = {}
    for x, by_pivot in links.items():
        partners = {t[0] for t in by_pivot.values()}
        assert len(partners) == 1
        gauge[x] = by_pivot[pivots[0]][1]
        key = tuple(by_pivot[p][1]^gauge[x] for p in pivots)
        assert sum(key) == 34
        groups[key].append(x)
    order = sorted(groups, key=lambda k: -len(groups[k]))
    assert [len(groups[k]) for k in order] == [30, 28, 2]
    assert Counter(zip(*order)) == Counter(PATTERNS * 17)
    classes = []
    for k in order:
        group = groups[k]
        pairs = [(x, links[x][pivots[0]][0]) for x in group if x < links[x][pivots[0]][0]]
        assert sorted(x for e in pairs for x in e) == sorted(group)
        classes.append(pairs)
    for p in pivots:
        first = {links[x][p][2] for x in groups[order[0]]}
        second = {links[x][p][2] for k in order[1:] for x in groups[k]}
        assert len(first) == len(second) == 1 and not first & second
        assert sum(links[x][p][1]^gauge[x] for x in links) % 2 == 0
    draw, keep = near_square_sample([(1 << 60)-1]*68, 60, Random(5251))
    assert draw == keep and len(keep) == 63

    def score(config, flip):
        exterior = {}
        for (a, b), group in zip(config, classes):
            for j, (x, y) in enumerate(group):
                # False bits in the gauge set by the first pivot.
                for site, value in ((x, j < a), (y, j < len(group)-b)):
                    exterior[site] = 1^gauge[site]^value^flip
        old = optimal_word(rows, exterior)
        loss = literal_score(rows, old)
        word = _physical_word(hidden, rows, kind, mapping, old, loss)
        assert literal_score(hidden, word) == loss
        return loss

    # Opposite ends of every received pair make the old loss zero.
    assert score([(0, 0)]*3, 0) == 0
    return score


def groups(d):
    labels = [(i, j) for i in range(d+1) for j in range(d+1-i)]
    index = {key: i for i, key in enumerate(labels)}
    size = [comb(d, i)*comb(d-i, j)*2**(d-i-j) for i, j in labels]
    steps = []
    for i, j in labels:
        m = d-i-j
        steps.append([(index[x], count) for x, count in (
            ((i-1, j), 2*i), ((i+1, j), m), ((i, j-1), 2*j), ((i, j+1), m))
                      if count])
    return labels, size, steps


def chart(lengths):
    parts = [groups(d) for d in lengths]
    labels = list(product(*(g[0] for g in parts)))
    shape = [len(g[0]) for g in parts]
    sides = np.indices(shape).reshape(3, -1)
    size = np.prod([np.array(p[1], np.int64)[u] for p, u in zip(parts, sides)], axis=0)
    assert sum(map(int, size)) == 2**(2*sum(lengths))
    cost = np.array([[sum(min(a[i^flip], b[j^flip]+c[k^flip]) for i, j, k in PATTERNS)
                      for a, b, c in labels] for flip in (0, 1)])
    parity = (sum(lengths)-np.array(labels).sum(axis=(1, 2))) % 2
    src, dst, counts = [], [], []
    for axis, (_, _, jumps) in enumerate(parts):
        stride = int(np.prod(shape[axis+1:]))
        for i, row in enumerate(jumps):
            picked = np.flatnonzero(sides[axis] == i)
            for j, count in row:
                src.append(picked)
                dst.append(picked+(j-i)*stride)
                counts.append(np.full(len(picked), count))
    u, v, count = map(np.concatenate, (src, dst, counts))
    n = 2*sum(lengths)
    assert np.all(parity[u] != parity[v])
    assert np.all(np.bincount(u, count) == n)
    return labels, size, cost, parity, (u, v, count)


def parameters(damage):
    powers = np.array([63-damage, damage])
    p = HOT**powers
    c = COLD**powers
    return p/p.sum(), .5*c[::-1]/c.sum()


def blocks(data, damage, t, scale):
    _, size, costs, par, (u, v, count) = data
    pi0, flip = parameters(damage)
    n = int(sum(map(int, size))).bit_length()-1
    mu = size*pi0[par]/2**(n-1)
    angle = np.column_stack([np.zeros(len(size)), costs[0], (costs[0]+costs[1])/2])
    a = np.sqrt(mu)[:, None]*np.exp(1j*scale*angle)
    b = np.zeros_like(a)
    hold = 1-flip[par]
    # Detailed balance of the raw neighbor counts gives the reverse rates.
    forward = count*flip[par[u]]/n
    back = count*(size[u]/size[v])*flip[par[v]]/n
    coef = np.sqrt(forward*back)

    def scatter(vec):
        return np.column_stack([np.bincount(u, line, minlength=len(size)) for line in vec.T])

    def disc(vec):
        return (hold[:, None]*vec + scatter(vec[v].real*coef[:, None]) +
                1j*scatter(vec[v].imag*coef[:, None]))

    for _ in range(t):
        a, b = -b, a+2*disc(b)
    clean = abs(a+disc(b))**2
    all_mass = hold[:, None]*abs(a+b)**2+scatter(
        abs(np.sqrt(forward)[:, None]*a[u]+np.sqrt(back)[:, None]*b[v])**2)
    assert np.max(abs(all_mass.sum(axis=0)-1)) < 1e-9
    assert np.min(all_mass-clean) > -1e-11
    return all_mass, clean


def dephased(n, damage, t):
    mu, p = parameters(damage)
    out = np.zeros(2)
    for k in range(n+1):
        g = 1-2*k/n
        d = np.diag(1-p)+g*sqrt(p.prod())*(np.ones((2, 2))-np.eye(2))
        a, b = np.diag(np.sqrt(mu)), np.zeros((2, 2))
        for _ in range(t):
            a, b = -b, a+2*d@b
        moved = (p[:, None]*a**2+p[::-1, None]*b[::-1]**2+
                 2*g*sqrt(p.prod())*a*b[::-1])
        out += ((1-p)*((a+b)**2).sum(axis=1)+moved.sum(axis=1))*(comb(n, k)/2**n)
    assert abs(out.sum()-1) < 1e-10
    return out


def raw_check():
    data = chart((1, 1, 1))
    labels, _, _, _, _ = data
    words = np.array(list(product(range(2), repeat=6)))
    bit = words.sum(axis=1) % 2
    index = np.array([labels.index(tuple((int(a+b == 2), int(a+b == 0))
                                        for a, b in row.reshape(3, 2))) for row in words])
    y = np.arange(64)[:, None] ^ [0, 1, 2, 4, 8, 16, 32]
    for damage in (0, 31):
        mu, p = parameters(damage)
        q = np.column_stack((1-p[bit], np.tile(p[bit, None]/6, (1, 6))))
        for t in (1, 4, 9):
            phase = np.exp(1j*.8*np.column_stack([np.zeros(64), data[2][0, index],
                                                  data[2][:, index].mean(axis=0)]))
            root = np.sqrt(mu[bit]/32)
            start = np.hstack([root[:, None]*phase, np.diag(root)])
            arc = np.sqrt(q)[:, :, None]*start[:, None, :]
            for _ in range(t):
                r = np.sqrt(q)[:, :, None]
                arc = (2*r*(r*arc).sum(axis=1, keepdims=True)-arc)[y, np.arange(7)]
            actual = (abs(arc)**2).sum(axis=1)
            ref = blocks(data, damage, t, .8)[0]
            assert np.max(abs(ref-np.array([actual[index == j, :3].sum(axis=0)
                                            for j in range(len(labels))]))) < 1e-10
            assert np.max(abs(dephased(6, damage, t)-np.array([
                actual[bit == j, 3:].sum() for j in range(2)]))) < 1e-10


def actual():
    data = chart((15, 14, 1))
    labels, size, cost, parity = data[:4]
    assert len(labels) == 48960 and np.any(cost[0] != cost[1])
    printed_scores = [recover(printed(kind)) for kind in (False, True)]
    passed = 32*17*cost.min(axis=0) < 3*2040
    for j in (int(np.argmax(cost[0]-cost[1])), int(np.argmax(cost[1]-cost[0])),
              int(np.argmax(cost.min(axis=0))), int(np.argmax(passed)), int(np.argmin(passed))):
        scores = [[check(labels[j], flip) for flip in range(2)] for check in printed_scores]
        assert all(pair == list(17*cost[:, j]) for pair in scores)
        print('two complete prices', labels[j], scores)
    for damage in (0, 31):
        mu, p = parameters(damage)
        rate = np.array([size[passed & (parity == j)].sum()/2**59 for j in range(2)])
        t = 60
        classical = mu@np.linalg.matrix_power(np.diag(1-p)+np.diag(p)[:, ::-1], t)
        print('damage, stop, classical, dephased', damage, mu@rate, classical@rate,
              dephased(60, damage, t)@rate)
        full, clean = blocks(data, damage, t, pi/4)
        for k, name in enumerate(('omitted', 'one', 'symmetric')):
            print(name, 'pass, clean hit, flagged hit, average loss at first orientation',
                  *(round(x, 10) for x in (full[passed, k].sum(), clean[passed, k].sum(),
                    (full-clean)[passed, k].sum(), (full[:, k]*cost[0]).sum()/4)))


if __name__ == '__main__':
    raw_check()
    actual()
