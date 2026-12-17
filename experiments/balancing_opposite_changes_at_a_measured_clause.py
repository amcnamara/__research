"""Test the coefficient at nonconstant visits in a proper replicated formula.

No inference about all inputs comes from this finite check. It checks
the crossing of the two visits and the effect of arbitrary exterior
coordinate insertions, without solving for the word from the print.
"""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from reading_measured_bits_from_pfaffian_tangents import H4


def bit(w, j):
    return (w >> (abs(j) - 1) & 1) ^ (j < 0)


def fixed(names):
    for a in product((1, -1), repeat=3):
        if a != (-1, 1, 1):
            yield tuple(i * t for i, t in zip(names, a))


def independent(rows):
    # The local signed literal matrix has exactly three columns.
    if len(rows) != 3:
        return 0
    a, b, c = rows
    return int(all((a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c)))


def local(j, passed):
    return (1 << j) ^ ((1 << ((j + 1) % 3)) if not passed else 0)


class Instance:
    def __init__(self, F, copies, dummy):
        self.n = max(abs(v) for row in F for v in row)
        self.periods = len(F) + dummy
        self.track = {}
        self.time = {}
        self.buffers = []
        self.num = 0
        self.at = []
        self.forest = set()
        self.cycle = defaultdict(list)
        self.private = []
        self.edge = defaultdict(list)
        self.original = {}
        self.clauses = []

        self.s = self.lock()
        tracks = range(2 * copies)
        names = range(1, self.n + 1)
        u = {(i, j): self.new() for i in names for j in tracks}
        self.track = {x: a for a, x in u.items()}
        self.main = {x for x in self.track} | {self.s}
        self.u = u
        for t in range(self.periods):
            self.period = t
            if t == 0:
                for x in u.values():
                    g = self.lock()
                    self.row((x, g, self.s), 7)
            if t < len(F):
                row = tuple(u[abs(x), 0] * (1 if x > 0 else -1) for x in F[t])
                self.original[t] = self.row(row, 1)
            for i in names:
                for j, k in product(tracks, repeat=2):
                    if j != k:
                        a = u[i, j] * (-1) ** (j % 2)
                        b = u[i, k] * (-1) ** (k % 2)
                        self.row((-a, b, -self.guard()), 4)
                for j in range(copies):
                    self.buffers.append(
                        self.row((u[i, 2 * j], u[i, 2 * j + 1], -self.guard()), 4)
                    )
        self.N = len(self.at)
        self.track_coord = {
            s: (i, j) for x, (i, j) in self.track.items() for s in self.cycle[x]
        }
        self.other = defaultdict(list)
        aux = {
            x: i for i, names0 in enumerate(self.private) for x in names0 if x != self.s
        }
        for j, row in enumerate(self.clauses):
            ids = {aux[abs(x)] for x in row if abs(x) in aux}
            assert len(ids) <= 1
            self.other[next(iter(ids), -1)].append(j)
        parent = {self.s: None}
        depth = {self.s: 0}
        self.order = [self.s]
        for x in self.order:
            for y, s in self.edge[x]:
                if y not in parent:
                    parent[y] = (x, s)
                    depth[y] = depth[x] + 1
                    self.order.append(y)
        assert len(parent) == len(self.edge) == self.num + len(self.clauses)
        assert max(depth.values()) == 4 and len(parent) == 1 + len(self.forest)
        self.parent = parent
        self.prefix = {x: slots[0] for x, slots in self.cycle.items()}

    def new(self):
        self.num += 1
        return self.num

    def lock(self):
        names = tuple(self.new() for _ in range(3))
        self.private.append(names)
        for j, row in enumerate(fixed(names)):
            self.row(row, 1 if j else 7)
        return names[0]

    def guard(self):
        g = self.lock()
        self.row((g, g + 1, self.s), 5)
        return g

    def row(self, row, mask):
        assert len(set(map(abs, row))) == 3
        c = len(self.clauses) + 1
        self.clauses.append(row)
        for j, v in enumerate(row):
            i = len(self.at)
            x = abs(v)
            if x in self.track:
                self.time[i] = self.period
            if mask >> j & 1:
                self.forest.add(i)
                self.edge[x].append((-c, i))
                self.edge[-c].append((x, i))
            self.cycle[x].append(i)
            self.at.append(v)
        return 3 * (c - 1)

    def exponents(self, y):
        A = [1] * self.N
        for s in self.buffers:
            x, _ = self.track_coord[s]
            j = self.time[s]
            d = bit(y[(j + 1) % len(y)], x) - bit(y[j], x)
            A[s] = 1 + d
            A[s + 1] = 1 - d
        return A

    def coefficient(self, y, S=(), external=(), marks=()):
        # Damage deletes all factors in S. External slots below N
        # are clause coordinates; the others are name coordinates.
        A = self.exponents(y)
        assert set(S).isdisjoint(marks)
        balance = Counter()
        for i in S:
            balance[abs(self.at[i])] -= A[i]
            balance[-1 - i // 3] -= A[i]
        if len(external) != len(set(external)):
            return 0
        added = defaultdict(list)
        B = set()
        for i in external:
            if i < self.N:
                balance[-1 - i // 3] += 1
                added[i // 3].append(1 << (i % 3))
            else:
                w = i - self.N
                B.add(w)
                balance[abs(self.at[w])] += 1
        flow = {}
        for x in reversed(self.order[1:]):
            t = balance[x]
            if not t:
                continue
            p, i = self.parent[x]
            if abs(t) > 1 or i in S:
                return 0
            # Positive means the two clause vectors are used.
            flow[i] = t if x > 0 else -t
            balance[p] += t
        if balance[self.s]:
            return 0

        # Track the two name contributions and the two possible
        # clause vectors for each site. Options are bitmasks abcd.
        intervals = {}
        allow = defaultdict(list)
        for x, sites in self.cycle.items():
            attempts = []
            for first in (0, 1):
                prev = first
                flags = []
                for i in sites:
                    need = 1 - prev - (i in B)
                    if need < 0:
                        break
                    if i in S:
                        r = 0
                    elif i in flow:
                        r = 5 if flow[i] > 0 else 10
                    elif A[i] != 1:
                        r = 15 if A[i] else 0
                    else:
                        r = 3 if need else 12
                    if r >> 1 & 1 != need or (i in marks and not r & 8):
                        break
                    flags.append(r)
                    prev = r >> 3
                else:
                    if prev == first:
                        attempts.append(flags)
            if not attempts:
                return 0
            if len(attempts) > 1:
                allow[x] = [0, 1]
            else:
                allow[x] = [0]
            for t, i in enumerate(sites):
                intervals[i] = tuple(a[t] for a in attempts)

        val = {}

        def group(j):
            for k in self.other[j]:
                row = added.get(k, [])[:]
                for h in range(3):
                    i = 3 * k + h
                    at = self.at[i]
                    r = intervals[i][val[abs(at)]]
                    if r & 1:
                        row.append(local(h, at < 0))
                    if r & 4:
                        row.append(local(h, at > 0))
                if not independent(row):
                    return 0
            return 1

        coeff = 0
        main = sorted(self.main)
        assert sum(len(allow[x]) > 1 for x in main) <= 12
        for primary in product(*(allow[x] for x in main)):
            val.update(zip(main, primary))
            if not group(-1):
                continue
            for j, names0 in enumerate(self.private):
                auxiliary = [x for x in names0 if x != self.s]
                total = 0
                for w in product(*(allow[x] for x in auxiliary)):
                    val.update(zip(auxiliary, w))
                    total ^= group(j)
                if not total:
                    break
            else:
                coeff ^= 1
        return coeff


def experiment():
    data = Instance(H4, 2, 4)
    print("H4", data.num, len(data.clauses), data.N - len(data.forest), flush=True)
    base = [3] * 8 + [0, 15, 0, 15]
    assert data.coefficient(base) == 1
    marked = [data.prefix[data.u[i, 0]] for i in range(1, 5)]
    assert [data.coefficient(base, marks=(m,)) for m in marked] == [1, 1, 0, 0]
    # All single-clause changes that violate their selected clause
    # leave all four tracks nonconstant.
    for t, row in enumerate(H4):
        y = base[:]
        y[t] = sum(1 << (abs(x) - 1) for x in row if x < 0)
        assert data.coefficient(y) == 0
    # Replace exactly the two sites in one buffer. Use genuine
    # coordinate vectors from that buffer at both endpoint changes.
    tests = Counter()
    rng = Random(1882088)
    for j in (7, 8):
        s = next(
            i
            for i in data.buffers
            if data.time[i] == j and data.track_coord[i] == (1, 0)
        )
        N = data.N
        ends = [data.cycle[abs(data.at[t])] for t in (s, s + 1)]
        out = [a[(a.index(t) + 1) % len(a)] for a, t in zip(ends, (s, s + 1))]
        # At this buffer determine the two required name columns.
        incoming = bit(base[j], 1)
        outgoing = bit(base[j + 1], 1)
        assert incoming != outgoing
        columns = [N + s + incoming, N + out[1 - outgoing]]
        # Try getting a clause coordinate from elsewhere.
        g = data.cycle[abs(data.at[s + 2])]
        boundary = N + g[(g.index(s + 2) + 1) % len(g)]
        # Replace the ordinary true guard's d by a basis vector.
        # This forces the tree edge at the guard to take ac. Its two
        # vectors span the first and third clause positions.
        assert [
            data.coefficient(base, S={s, s + 1}, external=[s + t, boundary, *columns])
            for t in range(3)
        ] == [0, 1, 0]
        for extra in ([s, s + 1], [s + 1, s + 2], [s, s + 2], [s, data.original[3]]):
            # Include one exchanged tree-path endpoint.
            external = extra + columns
            a = data.coefficient(base, S={s, s + 1}, external=external)
            y = base[:]
            y[10] ^= rng.choice((1, 2, 4, 8))
            b = data.coefficient(y, S={s, s + 1}, external=external)
            assert a == b
            tests[a] += 1
    assert all(tests[i] for i in range(2))
    print("two-site insertions", sorted(tests.items()), flush=True)


if __name__ == "__main__":
    experiment()
