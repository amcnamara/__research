"""Force one complete SAT word per marked cover on unchanged wires."""

import itertools

import numpy as np
from inverse_rank_on_balanced_demand_words import free, pack
from physical_fibers_above_a_signed_demand_cover import Fiber, paper


def additions(p):
    """Proper ternary clauses in indexed order. No witness argument."""
    rows = []
    start = p.start
    for q, seq, links in p.packets:
        rows.extend((start + int(v), 3, 4) for v in free(q, len(seq))[:, 0])
        start += len(paper(q, len(seq))[2])
        if links:
            rows.append((-links[-1], 3, 4))
            rows.extend((-b, a, 3) for a, b in itertools.pairwise(links[:-1]))
    for group, side in zip(p.pools, p.swaps, strict=True):
        for bit in (side, 1 - side):
            for i in range(60):
                v = i if bit else 73 + i
                rows.append((start + v, 3, 4))
                start += 264
        names = [p.mask[j] for j in group[60:73]]
        rows.extend((-b, a, 3) for a, b in itertools.pairwise(names))
    return start - 1, np.asarray(rows, dtype=np.int64)


def chosen_rank(f, *, reverse=False, changed=(), middle=False, miss=None):
    """Locate the canonical word in the old fiber. Extra modes are controls."""
    if f.augment:
        raise ValueError("base only")
    steps = []
    for group, (side, chart) in enumerate(zip(f.p.swaps, f.pools, strict=True)):
        k = 0
        offsets = []
        bits = [int(i < chart.T) for i in range(133)]
        if reverse:
            bits.reverse()
        if middle and group == 0:
            assert 60 < chart.T < 73
            bits[chart.T - 1 : chart.T + 1] = [0, 1]
        for i, x in enumerate(bits, 1):
            prior = chart.branch(i, k) if x else 0
            k += x
            digits = []
            for cut in chart.legs[i]:
                q = len(cut.names)
                weight = (-cut.base - cut.sign * k) % q
                opts = cut.choices(k)
                word = [int(i < weight) for i in range(q)]
                if cut.names == changed:
                    assert weight < q - 1
                    if weight == 0:
                        word = [1] * q
                    else:
                        word[weight - 1 : weight + 1] = [0, 1]
                hit = opts.index(tuple(word))
                digits.append((len(opts), hit))
            offsets.append((prior, digits))
        r = 0
        for a, ds in reversed(offsets):
            for n, j in reversed(ds):
                r = r * n + j
            r += a
        choices = []
        for u, b in enumerate((side, 1 - side)):
            available = [i for i, x in enumerate(bits) if x == b]
            for i in range(60):
                dest = i if b != reverse else 73 + i
                if miss == (group, 60 * u + i):
                    dest = 60 if b else 72
                idx = available.index(dest)
                choices.append((len(available), idx))
                available.pop(idx)
        steps.append((chart.count, pack([(chart.ways[0][0], r), (chart.pairs, pack(choices))])))
    return pack(steps)


def canonical(p, mark, digits):
    f = Fiber(p, mark, digits)
    w, n, suffix = f.unrank(chosen_rank(f))
    last, rows = additions(p)
    assert last == len(w) - 1 and suffix is None
    assert np.all((w[abs(rows)] == (rows > 0)).any(axis=1))
    return w, n + len(rows)
