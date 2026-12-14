"""Inverse for the numbered balanced demand witness, including its physical choices."""

from dataclasses import dataclass
from functools import cache
from math import isqrt

import numpy as np
from physical_fibers_above_a_signed_demand_cover import (
    LINK_LCM,
    SITE_LCM,
    Fiber,
    FrozenForest,
    paper,
)


def require(ok):
    if not ok:
        raise ValueError("invalid signed word or rank")


@dataclass(frozen=True)
class Code:
    mark: int
    digits: tuple
    rank: int


def emit(p, c):
    require(c.mark in (0, 1))
    return Fiber(p, c.mark, c.digits, True).unrank(c.rank)[0]


def pack(steps):
    rank = 0
    for n, v in reversed(steps):
        require(0 <= v < n)
        rank = n * rank + v
    return rank


@cache
def free(q, length):
    obj, _, private, _ = paper(q, length)
    off = {v: i for i, v in enumerate(private)}
    tree = FrozenForest(obj)
    basis = {e for _, _, e, _ in tree.links}
    chart = np.array([[off[v] for v in obj.real[q, e]] for e in tree.blank if e not in basis])
    require(chart.shape == (101, q))
    return chart


def inverse(p, w):
    """Raise ValueError on malformed bits. Wire zero is an unused sentinel."""
    require(isinstance(w, np.ndarray) and w.ndim == 1 and w.dtype == np.uint8)
    banks = p.start + sum(len(paper(q, len(seq))[2]) for q, seq, _ in p.packets)
    tail = banks + len(p.pools) * 120 * 264
    span = {3: 32, 5: 71, 133: 2332}
    require(len(w) == tail + len(p.pools) * span[133] + sum(span[q] for q, _, e in p.packets if e))
    require(w[0] == 2 and w[1:].max() <= 1)
    mark = int(w[1])
    sites = tuple(tuple(int(w[abs(p.mask[v])]) ^ int(p.mask[v] < 0) for v in g) for g in p.pools)
    digits = tuple(sum(b) - 59 for b in sites)
    f = Fiber(p, mark, digits, True)
    steps = []

    def read(length, m):
        nonlocal tail
        at = tail + length * (2 * length.bit_length() - 1)
        tail += span[length]
        return sum(int(w[at + i]) << i for i in range((m - 1).bit_length()))

    for bits, side, chart in zip(sites, p.swaps, f.pools, strict=True):
        slack = read(133, SITE_LCM)
        require(slack < chart.slack)
        offsets = []
        k = 0
        for s, x in enumerate(bits, 1):
            prior = chart.branch(s, k) if x else 0
            k += x
            links = []
            for e in chart.legs[s]:
                seq = e.choices(k)
                hit = seq.index(tuple(int(w[j]) for j in e.names))
                q = len(e.names)
                bonus = read(q, LINK_LCM[q])
                links.append((LINK_LCM[q], len(seq) * bonus + hit))
            offsets.append((prior, links))
        r = 0
        for prior, links in reversed(offsets):
            for n, v in reversed(links):
                require(v < n)
                r = n * r + v
            r += prior
        rows = w[banks : banks + 120 * 264].reshape(120, 264)[:, :133]
        banks += 120 * 264
        require(np.all(rows.sum(axis=1) == 1))
        inj = []
        for j, b in enumerate((side, 1 - side)):
            avail = [i for i, x in enumerate(bits) if x == b]
            for dest in rows[60 * j : 60 * j + 60].argmax(axis=1):
                at = avail.index(int(dest))
                inj.append((len(avail), at))
                avail.pop(at)
        steps.append(
            (
                chart.count,
                pack([(chart.ways[0][0], r), (chart.slack, slack), (chart.pairs, pack(inj))]),
            )
        )
    require(tail == len(w))
    at = p.start
    for q, seq, _ in p.packets:
        colors = w[at + free(q, len(seq))]
        require(np.all(colors.sum(axis=1) == 1))
        steps.append((q**101, pack([(q, int(b)) for b in colors.argmax(axis=1)])))
        at += len(paper(q, len(seq))[2])
    rank = pack(steps)
    other, _, _ = f.unrank(rank)
    require(np.array_equal(w, other))
    return Code(mark, digits, rank)


def rot_counts(a, n, bits):
    """For probabilities (a/n,1-a/n) assign addresses to I, XZ, +I, -I."""
    require(0 <= a <= n and n > 0 and bits >= 3)
    d = 1 << bits
    u, v = (2 * isqrt((j << (2 * bits - 4)) // n) for j in (a, n - a))
    pad = (d - u - v) // 2
    require(pad >= 0 and u + v + 2 * pad == d)
    return u, v, pad, pad


def numbered(p):
    """Ordinary signed triples in the original order, then the fixed extension."""
    from physical_fibers_above_a_signed_demand_cover import banks, unconditional

    yield np.array(p.header, dtype=np.int64)
    start = p.start
    for q, seq, _ in p.packets:
        _, raw, private, names = paper(q, len(seq))
        rename = np.zeros(max(max(private), max(names)) + 1, dtype=np.int64)
        rename[names] = seq
        rename[3] = 3
        rename[private] = np.arange(start, start + len(private))
        start += len(private)
        yield rename[abs(raw)] * np.sign(raw)
    for group, side in zip(p.pools, p.swaps, strict=True):
        rows, private = banks(side, 0)
        rename = np.zeros(137 + len(private), dtype=np.int64)
        rename[3] = 3
        rename[4:137] = [p.mask[j] for j in group]
        rename[137:] = np.arange(start, start + len(private))
        start += len(private)
        yield rename[abs(rows)] * np.sign(rows)
    yield unconditional(p)[1]


def acquire(blank, raw):
    """Read the entire numbered print given a public blank Printed template.

    The template is independent of the activation, history, trial, wire
    permutation, bank swaps and signs. Raw is a flat matrix of signed triples
    in canonical order. No auxiliary segmentation or counts are inputs.
    """
    from copy import deepcopy

    from one_pair_of_signed_demand_matrices_for_every_formula_size import pin, selected
    from physical_fibers_above_a_signed_demand_cover import banks, locations

    require(
        isinstance(raw, np.ndarray)
        and raw.ndim == 2
        and raw.shape[1] == 3
        and raw.dtype.kind == "i"
    )
    p = deepcopy(blank)
    banks_at = len(p.header) + sum(len(paper(q, len(s))[1]) for q, s, _ in p.packets)
    bank_span = len(banks(0, 0)[0])
    tail = banks_at + bank_span * len(p.pools)
    require(len(raw) >= tail)
    bits = []
    for v, ids in p.pin_rows.items():
        b = int(raw[ids.start, 2] > 0)
        bits.append(b)
        p.header[ids.start : ids.stop] = pin(v, b, len(ids) == 4)
        p.pins[v] = b
    n = len(p.gates) // 2
    require(n > 0)
    live = []
    fixed = []
    for i in range(n):
        flag, u, v = bits[3 * i : 3 * i + 3]
        if flag:
            live.append(i)
        if u == v:
            require(len(fixed) == i)
            fixed.append(1 - u)
        else:
            require((u, v) == (0, 1))
    require(len(live) <= 1)
    query = live[0] if live else None
    selected(n, query, 0, fixed)
    mask = sum(b << j for j, b in enumerate(bits[3 * n :]))
    # The cuts assigned to a pool depend only on its public incidence order.
    cuts = locations(p, [0] * p.start, [60] * len(p.pools), check=False)
    p.swaps = []
    rename = {}
    target = {}
    groups = []
    for j, g in enumerate(p.pools):
        require(tail + 9282 <= len(raw))
        row = [int(raw[tail + 60 * i, 0]) for i in range(133)]
        require(all(6 <= abs(x) < p.last for x in row))
        groups.append(tuple(abs(x) - 6 for x in row))
        for old, new in zip(g, row, strict=True):
            z = p.mask[old]
            rename[abs(z)] = new if z > 0 else -new
            target[abs(new) - 6] = new
        p.swaps.append(int(raw[banks_at + j * bank_span + 526, 1] == row[0]))
        tail += 9282 + sum(
            {3: 120, 5: 274}[len(c.names)] for i in range(1, 134) for c in cuts[j, i]
        )
    require(len(raw) == tail)
    require(sorted(map(abs, rename.values())) == list(range(6, p.last)))
    p.pools = groups
    p.mask = [target[j] for j in range(len(target))]
    for _, seq, _ in p.packets:
        for i, z in enumerate(seq):
            if abs(z) in rename:
                seq[i] = rename[abs(z)] if z > 0 else -rename[abs(z)]
    start = 0
    for block in numbered(p):
        end = start + len(block)
        require(np.array_equal(raw[start:end], block))
        start = end
    require(start == len(raw))
    return p, (mask, query, tuple(fixed))


def rank_path(k, r):
    """Zero-branch weight and total for each successive bit of a rank."""
    require(0 <= r < k)
    start = 0
    for j in reversed(range((k - 1).bit_length())):
        n = min(k - start, 2 << j)
        yield min(n, 1 << j), n
        start += (r >> j & 1) << j


def read_small(raw):
    """Numbered unamplified family. No parsed control or permutation input."""
    from math import comb

    from one_pair_of_signed_demand_matrices_for_every_formula_size import (
        Printed,
        Support,
    )

    require(
        isinstance(raw, np.ndarray)
        and raw.ndim == 2
        and raw.shape[1] == 3
        and len(raw) > 10
        and raw.dtype.kind == "i"
    )
    last = abs(int(raw[9, 0]))
    require(6 < last <= len(raw))
    n = 3
    while 6 + 133 * (14 * n + 8 * comb(n, 3)) < last:
        n += 1
    require(6 + 133 * (14 * n + 8 * comb(n, 3)) == last)
    # Locate the first live pin by the private link count of a public
    # blank. Its second clause differs for the two possible encodings.
    h = Support.small(n)
    blank = Printed(h, 0, mode="single", seed=11)
    start = next(iter(blank.pin_rows.values())).start
    require(start + 1 < len(raw))
    if tuple(raw[start + 1, :2]) == (3, -4):
        blank = Printed(h, 0, mode="balanced", seed=11)
    return acquire(blank, raw)


def exchange(p, x):
    """Basis action on the disjoint union. Bad encodings are fixed."""
    try:
        if isinstance(x, Code):
            y = emit(p, x)
            if inverse(p, y) == x:
                return y
        elif isinstance(x, np.ndarray):
            return inverse(p, x)
    except ValueError:
        pass
    return x
