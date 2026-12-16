"""Sharp 3K-2 changing reads on the named test.

Before the last charged read the graph consists of isolated pairs and
three-vertex paths. Terminal cut choice, including every flag of both
input copies, pays for two reads. The caller alone picks the cut.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

from counting_changing_reads_for_named_gate_inputs import Named, named
from reading_one_bit_from_the_current_signed_pair_bank import (
    ONE,
    ZERO,
    Choice,
    pack,
    run,
    satisfies,
    source,
    terminal,
    trial,
)
from reading_unknown_connections_through_the_signed_history import (
    decode,
    invert,
    values,
)
from selecting_an_earlier_reply_by_its_printed_location import wire


def missing(history):
    # Independent graph reconstruction. In every nontrivial component
    # each site is flexible. Remove every pair in the same component.
    seen = {}
    ends = []
    for u, v, x, y in history:
        # Each shared vertex must be the middle of a path of size 3.
        assert u not in seen
        if v in seen:
            w, k = seen[v]
            assert k == 1 - y and w < v and w != u
            ends.append((min(u, w), max(u, w)))
        seen[u] = (v, x)
        seen[v] = (u, y)
    return ends


def last_decode(e, h, pos):
    q = wire(e, h, missing(h)) - 1 - pos
    tag, i, j = e.decode(len(h), q)
    assert tag == "trial" and 0 <= i < j < e.H - 2
    return trial(h, i, j)


def mixed(a, b, z):
    return 1 - b if z else a


def signals(a, b, initial, final):
    # f = a when z=0 and 1-b otherwise. Off the diagonal these
    # alternatives always agree. On the diagonal use 00 and 11.
    if (initial, final) == (0, 0):
        return a, ONE, 0
    if (initial, final) == (1, 1):
        return ~b, ONE, 0
    if (initial, final) == (0, 1):
        return a, ~b, 0
    return ~a, b, 1


class Sharp(Named):
    def change(self, weights, rev):
        D = 8 * (max(c for _, c in weights) + 1)
        for second in (False, True):
            space = [self.p.site() for _ in range(D + len(weights))]
            unused = set(space)
            for i, (b, c) in enumerate(weights):
                j = i + D - (0 if second else 8 * c)
                assert j >= len(weights) and i < j
                self.edge(space[i], space[j], invert(b, rev ^ second))
                unused.remove(space[i])
                unused.remove(space[j])
            for x in unused:
                self.labels[x] = ZERO

    def store(self, u, v, x, y, z):
        # Physical order x, y, AND. The logical path is y, AND, x.
        # Force the comparator on its own two-site component.
        self.spans.append([(u + 1, y), (u + 2, ZERO), (u, x)])
        self.p.add(u + 1, u + 2, ~y, ZERO)
        self.p.add(u, u + 2, x, ONE)
        self.labels[u + 3] = ZERO
        self.edge(v, v + 1, Choice(None, 1 - z))
        self.labels[v + 2] = self.labels[v + 3] = ZERO
        # Reverse both variable charges, using the same gaps.
        self.edge(self.p.site(), self.p.site(), y)
        i = self.p.site()
        self.labels[self.p.site()] = ZERO
        k = self.p.site()
        self.p.add(i, k, ~x, ONE)
        self.spans.append([(k, ZERO), (i, ~x)])
        self.extra.append((u, u + 1))

    def close_last(self, regs, z, r, f):
        self.labels[regs[2 * z]] = self.labels[regs[2 * z + 1]] = ZERO
        M = z
        D = 4 * M * M
        p = self.p
        first = p.used
        p.used += 8 * D
        end = p.used - 4
        self.extra = []
        for j in range(D):
            a, b = self.labels[j % M], self.labels[(j // M) % M]
            x, y, c = signals(a, b, (j // (M * M)) % 2, j // (2 * M * M))
            self.store(first + 4 * j, end - 4 * j, x, y, c)

        weights = [
            [(source(r + off, k + 1), m * k) for k in range(z)]
            for off, m in ((2, 1), (10, M))
        ]
        weights.extend(
            [
                [(source(r + 16 + 5 * q + 3, z + 1), m * M * M)]
                for q, m in ((0, 1), (3, 2))
            ]
        )
        for block in weights:
            self.change(block, False)
        h = [(op.left, op.right, *op.if_zero) for op in p.calls]
        assert sorted(self.extra) == sorted(missing(h))
        baseline = wire(p.end, h, self.extra)
        q = p.end.right(len(h), ("trial", first + 2, end + 1))
        pos = baseline - 1 - q
        y = Choice(("left", len(h), pos))
        self.last = len(h), pos, first + 2, end + 1
        self.remember(y)
        # No more lookups. It is unnecessary to undo these four charges.
        last = self.K - 1
        left = [(6 * self.K + 2 * last, y)]
        right = [(6 * self.K + 2 * last + 1, y)]
        for j, group in enumerate([left, right]):
            for d in range(2):
                flag = self.flags[f + 2 * j + d]
                self.labels.pop(flag + 1)
                self.labels[flag + 2] = ONE
                group.append((flag + 1, invert(y, d)))
        for j in range(4):
            flag = self.flags[f + 4 + j]
            self.labels.pop(flag + 1)
            self.labels.pop(flag + 2)
            self.labels[flag + 3] = ONE
            left.append((flag + 1, invert(y, j // 2)))
            right.append((flag + 2, invert(~y, j % 2)))
        self.spans.extend([[a] for a in left] + [[(z, ZERO)]] + [[b] for b in right])
        return True

    def recover(self, e, h, pos):
        if len(h) == self.last[0]:
            return last_decode(e, h, pos)
        return decode(e, h, pos)


def local():
    for x, y in product(range(2), repeat=2):
        triples = [
            s
            for s in product(range(2), repeat=3)
            if s[1:] != (1 - y, 0) and (s[0], s[2]) != (x, 1)
        ]
        assert triples[0][2] == x * y and len(triples) == 4
        for i, j in combinations(range(3), 2):
            assert len({(s[i], s[j]) for s in triples}) == 3
    for t in product(range(2), repeat=4):
        for i, j in product(range(2), repeat=2):
            x, y, c = signals(Choice(None, i), Choice(None, j), t[0], t[3])
            z = t[2 * i + j]
            a = mixed(i, j, z)
            assert x.invert * y.invert ^ c == a
            assert i ^ a <= z <= j ^ a


def check(tape, x, g):
    K, p = tape.K, tape.p
    w = values(x, g)
    w.extend(t for i, j, _ in g for t in (w[i], w[j]))
    turn, pos, u, v = tape.last
    M = 6 * K - 1
    target = (2 * w[M] - 1) * (M + 1)
    i, j, t = g[-1]
    a = i + M * j + M * M * (t[0] + 2 * t[3])
    base = None
    for unit in (target, -target, 2 * x[0] - 1):
        raw = named(x, g, unit)
        H, C = pack(*raw)
        assert H == p.H
        h, cost = run(p, C, left=tape.recover)
        assert cost["left"] == 3 * K - 2
        if base is None:
            base = h
            off = wire(p.end, h[:turn], missing(h[:turn])) - 1 - pos
            assert p.end.decode(turn, off) == ("trial", u + 4 * a, v - 4 * a)
            assert h[turn][-2] == 1 - mixed(w[i], w[j], w[M])
        else:
            assert h == base
        # Check the threshold against every original clause. Only
        # verification knows the expected primary assignment.
        word = terminal(p, h)
        flip = False
        for k in p.path:
            if k < len(w) and w[k] != word[k]:
                flip = True
            if flip:
                word[k] ^= 1
        assert word[: len(w)] == w
        assert all((word[i], word[j]) != (r, s) for i, j, r, s in h)
        assert satisfies(C, word) == satisfies(raw[1], word) == (unit != -target)
    return a


def replay(K, count):
    p = Sharp(K).compile()
    rng = Random(1756 + K)

    def inp():
        if K == 1:
            for x, t in product(product((0, 1), repeat=2), product((0, 1), repeat=4)):
                yield [*x, 0, 1, 0], [(0, 1, t)]
            # Every address, including repeated predecessors.
            for i, j, a, b in product(range(5), range(5), range(2), range(2)):
                yield [rng.randrange(2) for _ in range(5)], [(i, j, [a, 1, 0, b])]
        else:
            for _ in range(count):
                x = [rng.randrange(2) for _ in range(5 * K)]
                g = [
                    (
                        rng.randrange(5 * K + k),
                        5 * K + k - 1,
                        [rng.randrange(2) for _ in range(4)],
                    )
                    for k in range(K)
                ]
                yield x, g

    trace = Counter(check(p, x, g) for x, g in inp())
    if K == 1:
        assert set(trace) == set(range(100))
    print(
        "gates",
        K,
        "runs",
        3 * sum(trace.values()),
        "addresses",
        len(trace),
        "changing",
        3 * K - 2,
        "bans",
        p.p.turns,
        "prefix",
        len(p.p.calls),
        flush=True,
    )


if __name__ == "__main__":
    local()
    for k, m in ((1, None), (2, 12), (3, 8), (5, 3), (9, 1)):
        replay(k, m)
