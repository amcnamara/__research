"""Signed reductions on occurrence labels and Fourier supports.

Calculate the selected wedge determinant directly over the integers
on a small sparse replica. Compare it to the normalized predicted sign.
Test the separate disjoint-clause Fourier decomposition modulo 101.
"""

from collections import Counter, defaultdict
from random import Random

from balancing_opposite_changes_at_a_measured_clause import H4, Instance, bit


class Replica(Instance):
    """Use only the visits to the clauses involving each bit, plus dummies."""

    def __init__(self, F, copies, dummy):
        self.n = max(abs(v) for row in F for v in row)
        self.track = {}
        self.time = {}
        self.buffers = []
        self.at = []
        self.num = 0
        self.cycle = defaultdict(list)
        self.private = []
        self.forest = set()
        self.edge = defaultdict(list)
        self.clauses = []
        self.s = self.lock()
        tracks = range(2 * copies)
        names = range(1, self.n + 1)
        u = {(i, j): self.new() for i in names for j in tracks}
        self.track = {x: a for a, x in u.items()}
        self.visits = {i: [] for i in names}
        self.original = []
        for t, row in enumerate([*F, *([()] * dummy)]):
            self.period = t
            if row:
                self.original.append(
                    self.row(tuple(u[abs(x), 0] * (1 if x > 0 else -1) for x in row), 1)
                )
            for i in sorted(map(abs, row)) if row else names:
                if not self.visits[i]:
                    for j in tracks:
                        self.row((u[i, j], self.lock(), self.s), 7)
                self.visits[i].append(t)
                for j in tracks[1:]:
                    a, b = (
                        u[i, j - 1] * (-1) ** ((j - 1) % 2),
                        u[i, j] * (-1) ** (j % 2),
                    )
                    self.row((-a, b, -self.guard()), 4)
                    self.row((a, -b, -self.guard()), 4)
                for j in range(copies):
                    self.buffers.append(
                        self.row((u[i, 2 * j], u[i, 2 * j + 1], -self.guard()), 4)
                    )
        self.N = len(self.at)
        assert self.N == 3 * len(self.clauses)
        assert len(self.forest) == self.num + len(self.clauses) - 1
        self.next_visit = {
            (i, a): b
            for i, ts in self.visits.items()
            for a, b in zip(ts, ts[1:] + ts[:1])
        }
        self.last = {v[-1] for v in self.cycle.values()}
        self.buffer = {i for s in self.buffers for i in (s, s + 1)}

    def word(self, rng):
        y = {}
        for t, row in enumerate(H4):
            while True:
                w = rng.randrange(16)
                if any(bit(w, v) for v in row):
                    break
            for v in row:
                y[abs(v), t] = bit(w, abs(v))
        for i, visits in self.visits.items():
            dummy = [t for t in visits if t >= len(H4)]
            assert len(dummy) >= 2
            for t in dummy:
                y[i, t] = rng.randrange(2)
            y[i, dummy[1]] = 1 - y[i, dummy[0]]
        return y

    def cycle_data(self, rng=None):
        path = {}
        for x, v in self.cycle.items():
            u = v[:]
            if rng is not None:
                if x not in self.track:
                    rng.shuffle(u)
                else:
                    w = 0
                    for j, s in enumerate(v):
                        if s in self.buffer:
                            u[w:j] = rng.sample(u[w:j], j - w)
                            w = j + 1
            path.update(zip(u, u[1:] + u[:1]))
        return path

    def choices(self, y):
        auxiliary = {z: int(z == v[0]) for v in self.private for z in v}
        for i, lit in enumerate(self.at):
            name = abs(lit)
            if name not in self.track:
                a = b = auxiliary[name]
            else:
                x, j = self.track[name]
                t = self.time[i]
                a = y[x, t] ^ (j % 2)
                b = (y[x, self.next_visit[x, t]] ^ (j % 2)) if i in self.buffer else a
            yield 1 - a, b


def determinant(cols):
    # Sparse, no division. Every column has at most two entries,
    # equal to +/-1 with opposite signs when both are present.
    order = []
    pivots = {}
    sign = 1
    for col in cols:
        v = col.copy()
        while v:
            j = min(v)
            if j not in pivots:
                s = v[j]
                assert s in (-1, 1)
                sign *= s
                order.append(j)
                pivots[j] = {i: z * s for i, z in v.items()}
                break
            a = v[j]
            for i, z in pivots[j].items():
                v[i] = v.get(i, 0) - a * z
                if v[i] == 0:
                    del v[i]
        else:
            return 0
    assert sorted(order) == list(range(len(order)))
    seen = set()
    for i in range(len(order)):
        if i not in seen:
            sign *= -1
            while i not in seen:
                seen.add(i)
                i = order[i]
                sign *= -1
    return sign


def direct(data, choices, pi, marks=(), labels=(), insertions=None):
    # Columns in actual factor order. No sorting by name or sign prediction.
    cols = []
    for i, (first, second) in enumerate(choices):
        if insertions and i in insertions:
            cols.extend(insertions[i])
            continue
        for v, used in enumerate((first, second)):
            if not used:
                continue
            c = {i: 1}
            if v != (data.at[i] > 0):
                c[i + 1 if i % 3 < 2 else i - 2] = -1
            s = -1 if i in labels else 1
            if v:
                if i in data.last and len(data.cycle[abs(data.at[i])]) % 2 == 0:
                    s *= -1
                if i in marks:
                    s *= -1
            cols.extend((c, {data.N + (pi[i] if v else i): s}))
    assert len(cols) == 2 * data.N
    return determinant(cols)


def signed_cases():
    data = Replica(H4, 2, 3)
    rng = Random(1882091)
    pi = data.cycle_data()
    tests = Counter()
    changed = Counter()
    for trial in range(12):
        y = data.word(rng)
        choices = list(data.choices(y))
        nominal = direct(data, choices, pi)
        assert nominal in (-1, 1)
        marks = set(rng.sample(range(data.N), data.N // 3))
        labels = set(rng.sample(range(data.N), data.N // 2))
        expected = sum(choices[i][1] for i in marks) + sum(
            sum(choices[i]) for i in labels
        )
        # Arbitrary permutations within visits. Also change the three
        # successors of equally marked exits to get another single cycle.
        other = data.cycle_data(rng)
        cycle = data.cycle[next(x for x in data.track if data.track[x] == (1, 0))]
        ordered = [cycle[0]]
        while other[ordered[-1]] != ordered[0]:
            ordered.append(other[ordered[-1]])
        assert len(ordered) == len(cycle)
        i, j, k = [s for s in ordered if choices[s][1] == trial % 2][:3]
        other[i], other[j], other[k] = other[j], other[k], other[i]
        loop = {ordered[0]}
        q = other[ordered[0]]
        while q not in loop:
            loop.add(q)
            q = other[q]
        assert len(loop) == len(cycle)
        assert direct(data, choices, other, marks, labels) == nominal * (-1) ** expected
        tests[nominal, expected % 2] += 1
        # Omit both free sites of a changing buffer. Reinsert the
        # two name units and two clause units in this order.
        s = next(s for s in data.buffers if sum(choices[s]) != 1)
        t = s if sum(choices[s]) == 2 else s + 1
        for a, b in ((0, 1), (1, 0), (0, 2), (1, 2)):
            wedge = [{data.N + t: 1}, {data.N + pi[t]: 1}, {s + a: 1}, {s + b: 1}]
            insertion = {s: wedge, s + 1: []}
            ratio = direct(data, choices, pi, insertions=insertion) * nominal
            # Compare on distant changes, preserving legal clause words.
            y1 = data.word(rng)
            x = data.track[abs(data.at[s])][0]
            for h in (data.time[s], data.next_visit[x, data.time[s]]):
                for p in y:
                    if p[1] == h:
                        y1[p] = y[p]
            for v, ts in data.visits.items():
                if len({y1[v, t] for t in ts}) == 1:
                    y1[v, ts[-1]] ^= 1
            assert all(
                len({y1[v, t] for t in ts}) == 2 for v, ts in data.visits.items()
            )
            c1 = list(data.choices(y1))
            assert ratio == direct(data, c1, pi, insertions=insertion) * direct(
                data, c1, pi
            )
            changed[ratio] += 1
    assert len(tests) == 4
    assert set(changed) == {-1, 0, 1}
    print(
        data.num,
        len(data.clauses),
        data.N - len(data.forest),
        sorted(tests.items()),
        sorted(changed.items()),
        flush=True,
    )


P = 101


def add_to(table, index, value):
    updated = (table.get(index, 0) + value) % P
    if updated:
        table[index] = updated
    elif index in table:
        del table[index]


def update(out, s, f, w):
    for m, c in f.items():
        add_to(out, m ^ w, c * s)


def chi(mask, x):
    return (-1) ** ((mask & x).bit_count() % 2)


def split(coeffs, banned):
    if not coeffs:
        return []
    if not banned:
        raise ValueError("nonzero at a legal word")
    a, *tail = banned
    parts = [{} for _ in range(8)]
    for m, c in coeffs.items():
        add_to(parts[m & 7], m >> 3, chi(a, m & 7) * c)
    pivot = min(range(8), key=lambda j: len(parts[j]))
    u = parts[pivot]
    # Each triple (row, multiplier mask, scalar) stands for
    # a multiple of the indicated clause violation.
    result = [(0, m << 3, 8 * v % P) for m, v in u.items()]
    for j, d in enumerate(parts):
        if j == pivot:
            continue
        update(d, -1, u, 0)
        for i, m, c in split(d, tail):
            result.append((i + 1, (m << 3) | j, c * chi(a, j) % P))
    assert 8 * len(result) <= len(coeffs) ** 2
    return result


def expand(proof, banned):
    out = {}
    for i, m, c in proof:
        for j in range(8):
            add_to(out, m ^ (j << (3 * i)), c * chi(j, banned[i]) * pow(8, -1, P))
    return out


def collapse(m, order):
    z = 0
    for i, v in enumerate(order):
        if m >> i & 1:
            z ^= 1 << v
    return z


def logical(f, order):
    out = {}
    for m, c in f.items():
        add_to(out, collapse(m, order), c)
    return out


def value(f, w):
    return sum(chi(m, w) * c for m, c in f.items()) % P


def lifted_test():
    # The old formula forces x_4=0. Partition all assignments with
    # x_4=1 by one failed clause. Move its three marks to that visit.
    banned = [sum((v < 0) << i for i, v in enumerate(row)) for row in H4]
    order = [abs(v) - 1 for row in H4 for v in row] + list(range(4))
    proof = []
    used = set()
    for w in range(8, 16):
        i = next(i for i, row in enumerate(H4) if not any(bit(w, v) for v in row))
        missing = next(v for v in range(4) if v not in order[3 * i : 3 * i + 3])
        used.add(i)
        proof.extend([(i, 0, -1), (i, 1 << (24 + missing), -chi(w, 1 << missing))])
    f = expand(proof, banned)
    assert logical(f, order) == {0: P - 1, 8: 1}
    # Its value vanishes on all local satisfying tests. An unshifted
    # single mark on its own does not satisfy that stronger premise.
    try:
        split({0: P - 1, 1 << 27: 1}, banned)
    except ValueError:
        pass
    else:
        raise AssertionError
    recovered = split(f, banned)
    assert f == expand(recovered, banned)
    print("x4", len(used), len(f), len(recovered), logical(f, order))
    rng = Random(1882092)
    costs = []
    for _ in range(24):
        h = {}
        m0 = rng.getrandbits(28)
        for _ in range(5):
            update(h, rng.randint(1, P - 1), f, m0 ^ rng.getrandbits(6))
        cert = split(h, banned)
        assert h == expand(cert, banned)
        g = logical(h, order)
        for w in range(16):
            assert (
                value(g, w)
                == sum(
                    c * chi(collapse(mask, order), w)
                    for i, mask, c in cert
                    if not any(bit(w, v) for v in H4[i])
                )
                % P
            )
        costs.append((len(h), len(cert)))
    print("shifted", len(costs), min(costs), max(costs))


if __name__ == "__main__":
    signed_cases()
    lifted_test()
