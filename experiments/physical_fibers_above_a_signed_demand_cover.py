"""Exact counts and unranking on the received indexed AffinePrint/Printed.

Assumptions are the actual packet ordering, fixed mask and pool membership.
No SAT search occurs: the pair of residues and the marker are supplied.
Adding a suffix gives separately ranked compensated words.
"""

from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import product
from math import comb, factorial, lcm, perm, prod

import numpy as np
from check_common_zeros_against_four_numbered_demand_rows import banks, paper
from crossed_charge_graphs_with_separate_token_pools import FrozenForest, bit

SITE = {60 + i: comb(13, i) for i in range(14)}
SITE_LCM = lcm(*SITE.values())
LINK = {q: {i: (2 if i in (0, q) else comb(q, i)) for i in range(q + 1)} for q in (3, 5)}
LINK_LCM = {q: lcm(*w.values()) for q, w in LINK.items()}


@cache
def options(q, r):
    return tuple(w for w in product((0, 1), repeat=q) if sum(w) % q == r)


@dataclass(frozen=True)
class Cut:
    names: tuple
    base: int
    sign: int

    def choices(self, k):
        return options(len(self.names), (-self.base - self.sign * k) % len(self.names))

    def count(self, k, aug):
        return LINK_LCM[len(self.names)] if aug else len(self.choices(k))


def locations(p, ctrl, totals, *, check=True):
    """A raw 40-place boundary sees at most one incomplete pool visit."""
    targets = defaultdict(list)
    groups = [tuple(p.mask[i] for i in g) + (-p.last, p.last) for g in p.pools]
    key = {abs(row[0]): j for j, row in enumerate(groups)}
    signal = []
    links = []
    back = []
    for q, row, out in p.packets:
        assert row[: len(back)] == back
        signal += row[len(back) : len(row) - len(out)]
        back = [-v for v in out]
        if out:
            assert len(signal) == 40 * (len(links) + 1)
            links.append(tuple(out))
            continue
        total = sum(int(bit(ctrl, v)) for v in signal[:q])
        assert (len(signal) - q) % 135 == 0
        n = 0
        for at in range(q, len(signal), 135):
            g = key[abs(signal[at])]
            group = groups[g]
            sign = 1 if signal[at] == group[0] else -1
            assert tuple(signal[at : at + 135]) == tuple(sign * v for v in group)
            while n < len(links) and 40 * (n + 1) <= at + 135:
                run = 40 * (n + 1) - at
                assert 1 <= run <= 135
                pos = min(133, run)
                prefix = total + (pos if sign == -1 else 0)
                prefix += sum(int(bit(ctrl, v)) for v in signal[at + pos : at + run])
                targets[g, pos].append(Cut(links[n], prefix, sign))
                n += 1
            t = totals[g] + 1
            total += t if sign == 1 else 135 - t
        assert n == len(links)
        if check and total % q:
            raise ValueError("field cover does not solve a printed equation")
        signal, links = [], []
    assert not signal and not back
    return targets


class Digits:
    def __init__(self, i):
        self.value = int(i)

    def take(self, n):
        self.value, r = divmod(self.value, n)
        return r


class Pool:
    def __init__(self, j, T, cuts, aug):
        self.T = T
        self.aug = aug
        self.end = 133
        self.slack = SITE_LCM // SITE[T] if aug else 1
        self.legs = [cuts[j, s] for s in range(self.end + 1)]
        # Store only reachable prefix states.
        self.ways = [{} for _ in range(self.end + 1)]
        self.ways[-1][T] = 1
        for s in reversed(range(self.end)):
            for k in range(max(0, T + s - self.end), min(s, T) + 1):
                self.ways[s][k] = sum(self.branch(s + 1, k + x) for x in (0, 1))
        self.pairs = perm(T, 60) * perm(133 - T, 60)
        self.count = self.ways[0][0] * self.pairs * self.slack
        if aug:
            links = prod(LINK_LCM[len(e.names)] for L in self.legs for e in L)
            assert self.count == factorial(133) // factorial(13) * SITE_LCM * links

    def branch(self, s, k):
        return self.ways[s].get(k, 0) * prod(e.count(k, self.aug) for e in self.legs[s])

    def select(self, idx):
        r = Digits(idx)
        selected = []
        privates = []
        weighted = Digits(r.take(self.ways[0][0]))
        k = 0
        for s in range(1, self.end + 1):
            n = self.branch(s, k)
            x = int(weighted.value >= n)
            if x:
                weighted.value -= n
                k += 1
            selected.append(x)
            assert k in self.ways[s]
            for e in self.legs[s]:
                seq = e.choices(k)
                rank = weighted.take(e.count(k, self.aug))
                extra, hit = divmod(rank, len(seq))
                privates.append((e.names, seq[hit], extra))
        assert not weighted.value and k == self.T
        return selected, privates, r.take(self.slack), r.take(self.pairs)


def injection(bits, side, index):
    r = Digits(index)
    rows = np.zeros((120, 264), dtype=np.uint8)
    t = 0
    for b in (side, 1 - side):
        avail = [i for i, v in enumerate(bits) if v == b]
        for _ in range(60):
            dest = avail.pop(r.take(len(avail)))
            rows[t, dest] = 1
            rows[t, 133:] = dest <= np.arange(1, 132)
            t += 1
    assert r.value == 0
    return rows.ravel()


def flow_digit(obj, q, private, names, bits, index):
    """Arbitrary cotree values. Each circulation has one private word."""
    tree = FrozenForest(obj)
    free = dict(tree.blank)
    need = tree.initial.copy()
    val = dict(zip(names, bits, strict=True))
    for j, (u, _) in obj.source.items():
        need[u] += val[j]
    basis = {e for _, _, e, _ in tree.links}
    assert len(free) - len(basis) == 101
    rank = Digits(index)
    for e in free:
        if e not in basis:
            v = rank.take(q)
            free[e] = v
            need[e[0]] -= v
            need[e[1]] += v
    assert rank.value == 0
    for u, v, e, sign in reversed(tree.links):
        free[e] = sign * need[v] % q
        need[u] += need[v]
    assert need[tree.root] % q == 0
    for u, es in obj.inc.items():
        local = obj.view(q, u, val.get(obj.pin.get(u), 0), (free[e] for e in es))
        for j, b in local.items():
            assert val.setdefault(j, b) == b
    return np.array([val[j] for j in private], dtype=np.uint8)


class Suffix:
    """A deterministic proper-ternary population counter and bounded rank.
    Wire 3 is already fixed false. The ranks are the only new choices.
    """

    def __init__(self, word):
        self.z = list(map(int, word))
        self.rows = []

    def wire(self, b):
        self.z.append(int(b))
        return len(self.z) - 1

    def gate(self, x, y, f):
        assert abs(x) != abs(y)
        v = self.wire(f(bit(self.z, x), bit(self.z, y)))
        for a, b in product((0, 1), repeat=2):
            self.rows.append((-x if a else x, -y if b else y, v if f(a, b) else -v))
        return v

    def cutoff(self, names, weights, idx):
        def land(a, b):
            return a & b

        def lor(a, b):
            return a | b

        def ne(a, b):
            return a ^ b

        total = [3] * len(names).bit_length()
        for x in names:
            carry = x
            for j, y in enumerate(total):
                total[j] = self.gate(carry, y, ne)
                if j + 1 < len(total):
                    carry = self.gate(carry, y, land)
        L = lcm(*weights.values())
        k = sum(bit(self.z, x) for x in names)
        assert sum(self.z[z] << i for i, z in enumerate(total)) == k
        assert 0 <= idx < L // weights[k]
        free = [self.wire(idx >> i & 1) for i in range((L - 1).bit_length())]
        for h, a in weights.items():
            match = -4
            for i, j in enumerate(total):
                match = self.gate(match, j if h >> i & 1 else -j, land)
            cap = L // a
            if cap == 1 << len(free):
                continue
            less = 5
            for i, j in enumerate(free):
                less = self.gate(less, -j, lor if cap >> i & 1 else land)
            self.rows.append((-match, less, 3))


def unconditional(p):
    """Return the fixed new clauses on YES and NO, before a trial or cover.

    The dummy values witness only the local counter ranges. Neither their
    assigned bits nor the auxiliary values are part of the printed input.
    """
    n = p.start + sum(len(paper(q, len(s))[2]) for q, s, _ in p.packets) + len(p.pools) * 120 * 264
    dummy = np.zeros(n, dtype=np.uint8)
    cuts = locations(p, dummy, [60] * len(p.pools), check=False)
    for pool in p.pools:
        for i, j in enumerate(pool):
            v = p.mask[j]
            dummy[abs(v)] = int(i < 60) ^ int(v < 0)
    tail = Suffix(dummy)
    for j, g in enumerate(p.pools):
        tail.cutoff([p.mask[k] for k in g], SITE, 0)
        for pos in range(134):
            for link in cuts[j, pos]:
                tail.cutoff(link.names, LINK[len(link.names)], 0)
    return len(tail.z) - 1, np.asarray(tail.rows, dtype=np.int64)


class Fiber:
    def __init__(self, p, mark, digits, augment=False):
        self.p = p
        self.mark = mark
        self.augment = augment
        if len(digits) != len(p.pools) or not all(1 <= x <= 14 for x in digits):
            raise ValueError("expected one nonzero CRT digit per pool")
        self.totals = [59 + int(x) for x in digits]
        try:
            self.ctrl = p.controls(mark, p.word([int(x) - 1 for x in digits]))
        except AssertionError as err:
            raise ValueError("inconsistent marker or cover") from err
        cuts = locations(p, self.ctrl, self.totals)
        self.pools = [Pool(i, t, cuts, augment) for i, t in enumerate(self.totals)]
        self.graph_factor = prod(q**101 for q, _, _ in p.packets)
        self.count = prod(f.count for f in self.pools) * self.graph_factor

    def unrank(self, index):
        """Build and check the whole original word plus any optional suffix."""
        if not 0 <= index < self.count:
            raise ValueError("bad rank")
        p = self.p
        n = (
            p.start
            + sum(len(paper(q, len(s))[2]) for q, s, _ in p.packets)
            + len(p.pools) * 120 * 264
        )
        word = np.full(n, 2, dtype=np.uint8)
        for j, b in self.ctrl.items():
            word[j] = b
        extra = []
        rank = Digits(index)
        tokens = []
        for j, (pool, side, chart) in enumerate(zip(p.pools, p.swaps, self.pools, strict=True)):
            bits, wires, slack, place = chart.select(rank.take(chart.count))
            names = tuple(p.mask[i] for i in pool)
            for k, b in zip(names, bits, strict=True):
                word[abs(k)] = b ^ int(k < 0)
            extra.append((names, SITE, slack))
            for link, values, bonus in wires:
                word[list(link)] = values
                extra.append((link, LINK[len(link)], bonus))
            tokens.append(injection(bits, side, place))

        def score(rows):
            assert np.all((word[abs(rows)] == (rows > 0)).any(axis=1))
            return len(rows)

        at = p.start
        total = score(np.array(p.header))
        for q, seq, _ in p.packets:
            obj, raw, private, names = paper(q, len(seq))
            end = at + len(private)
            ids = np.zeros(max(max(private), max(names)) + 1, dtype=np.int64)
            ids[names] = seq
            ids[3] = 3
            ids[private] = np.arange(at, end)
            local = tuple(int(word[abs(i)]) ^ int(i < 0) for i in seq)
            word[at:end] = flow_digit(obj, q, private, names, local, rank.take(q**101))
            total += score(ids[abs(raw)] * np.sign(raw))
            at = end
        assert not rank.value
        for g, side, bits in zip(p.pools, p.swaps, tokens, strict=True):
            rows, _ = banks(side, 0)
            end = at + len(bits)
            ids = np.zeros(137 + len(bits), dtype=np.int64)
            ids[3] = 3
            ids[4:137] = [p.mask[i] for i in g]
            ids[137:] = np.arange(at, end)
            word[at:end] = bits
            total += score(ids[abs(rows)] * np.sign(rows))
            at = end
        assert at == len(word) and np.max(word[1:]) <= 1
        if not self.augment:
            return word, total, None
        tail = Suffix(word)
        for names, weights, bonus in extra:
            tail.cutoff(names, weights, bonus)
        word = np.array(tail.z, dtype=np.uint8)
        appendix = np.asarray(tail.rows, dtype=np.int64)
        total += score(appendix)
        return word, total, appendix
