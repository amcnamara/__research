"""One matrix for every prefix, with a trit at each vertex controlling divergence.

The natural Boolean circuit precedes the optional quadratic-size strip.
A witness at a nonzero release costs one tree traversal and gate evaluation.
At zero the residual Boolean formula is arbitrary. No SAT oracle is used by
the default reader. False means certified empty, None means outside.
"""

from itertools import product
from math import isqrt

from implication_pair_selection import solve_binary
from recovering_the_clause_matrix_of_a_single_ternary_strip import recover


def graph(s):
    """Identity plus eight labelled MGG neighbours across the two copies."""
    v = s * s

    def site(x, y):
        return (x % s) * s + y % s

    return [
        (site(x, y), v + site(i, j))
        for x in range(s)
        for y in range(s)
        for (i, j) in [
            (x, y),
            (x + 2 * y, y),
            (x + 2 * y + 1, y),
            (x - 2 * y, y),
            (x - 2 * y - 1, y),
            (x, y + 2 * x),
            (x, y + 2 * x + 1),
            (x, y - 2 * x),
            (x, y - 2 * x - 1),
        ]
    ]


def fill(h, edges, m, root, need, fixed=None, component=None):
    """Keep the specified edge labels. The remaining edges must be connected."""
    flow = {} if fixed is None else fixed.copy()
    adj = [[] for _ in range(h)]
    for e, (a, b) in enumerate(edges):
        if e in flow:
            continue
        adj[a].append((b, e, 1))
        adj[b].append((a, e, -1))
    parent = {root: None}
    order = [root]
    for a in order:
        for b, e, d in adj[a]:
            if b not in parent:
                parent[b] = (a, e, -d)
                order.append(b)
    if set(order) != component if component is not None else len(order) != h:
        return
    left = need.copy()
    for e, x in flow.items():
        a, b = edges[e]
        left[a] -= x
        left[b] += x
    for a in reversed(order[1:]):
        b, e, d = parent[a]
        flow[e] = d * left[a] % m
        left[b] += left[a]
    return [flow.get(i, 0) for i in range(len(edges))]


def digit(z):
    return int(z > 0), int(z == 2)


def signed(w, x):
    return int(w[abs(x)] == (x > 0))


def valid(w, rows):
    return all(any(signed(w, x) for x in row) for row in rows)


class Model:
    def __init__(self, s, rows):
        h = self.h = 2 * s * s
        assert s >= 1 and len(rows) <= h
        self.rows = [tuple(sorted(set(row))) for row in rows] + [(1, -1)] * (
            h - len(rows)
        )
        self.rows = [tuple(sorted(row)) for row in self.rows]
        assert all(
            len(row) <= 3 and all(0 < abs(x) <= h for x in row) for row in self.rows
        )
        self.edges = graph(s)
        b = self.width = (9 * h + 1).bit_length()
        self.mod = (1 << b) - 1
        assert self.mod > 9 * h
        self.B = 0
        self.digits = [(self.next(), self.next()) for _ in range(2 * h)]
        self.pay = [self.next() for _ in range(h)]
        self.bits = [[self.next() for _ in range(b)] for _ in self.edges]
        self.one = self.next()
        self.gates = []
        self.cnf = [
            (p,)
            + tuple((1 if k > 0 else -1) * self.digits[h + abs(k) - 1][0] for k in row)
            for row, p in zip(self.rows, self.pay, strict=True)
        ]
        self.cnf.extend((p, -self.digits[h + i][1]) for i, p in enumerate(self.pay))
        self.cnf.append((self.one,))
        self.trits = [
            (-self.OR(a, b), self.XOR(a, b), self.AND(a, b)) for a, b in self.digits
        ]
        self.ports = [[] for _ in range(h)]
        for e, (a, c) in enumerate(self.edges):
            self.ports[a].append((e, 1))
            self.ports[c].append((e, -1))
        self.test = []
        self.windows = []
        for v, ports in enumerate(self.ports):
            assert len(ports) == 9
            first = len(self.cnf)
            words = [[d * x for x in self.bits[e]] for e, d in ports]
            # For modulus M=2^b-1 complement represents negation.
            # Add M-pay, sum in ordinary binary, then fold twice.
            total = [-self.pay[v]] + [self.one] * (b - 1) + [-self.one] * 4
            for word in words:
                total = self.add(total, word)
            z = self.add(total[:b] + [-self.one], total[b:])
            z = self.add(z[:b] + [-self.one], z[b:])
            low = -self.OR(self.AND(z[3], self.any(z[:3])), self.any(z[4:]))
            ok = self.OR(low, -self.any([-x for x in z[:b]]))
            self.test.append(ok)
            self.cnf.append((*self.digits[v], ok))
            self.windows.append(range(first, len(self.cnf)))

    def next(self):
        self.B += 1
        return self.B

    def OR(self, x, y):
        z = self.next()
        self.gates.append((z, x, y, False))
        self.cnf.extend(((-z, x, y), (z, -x), (z, -y)))
        return z

    def AND(self, x, y):
        return -self.OR(-x, -y)

    def XOR(self, x, y):
        z = self.next()
        self.gates.append((z, x, y, True))
        self.cnf.extend(((-x, -y, -z), (-x, y, z), (x, -y, z), (x, y, -z)))
        return z

    def any(self, items):
        a = items[0]
        for x in items[1:]:
            a = self.OR(a, x)
        return a

    def add(self, first, second):
        out = []
        carry = -self.one
        for i, x in enumerate(first):
            y = second[i] if i < len(second) else -self.one
            xy = self.XOR(x, y)
            out.append(self.XOR(xy, carry))
            carry = self.OR(self.AND(x, y), self.AND(xy, carry))
        return out

    def evaluate(self, x, t, pay, flow, raw_digits=None):
        """Run the gates even when the input violates the last check."""
        w = {self.one: 1}
        for (a, b), z in zip(self.digits, x + t, strict=True):
            w[a], w[b] = digit(z)
        if raw_digits:
            w.update(raw_digits)
            assert [w[a] + w[b] for a, b in self.digits] == x + t
        w.update(zip(self.pay, pay, strict=True))
        for z, slots in zip(flow, self.bits, strict=True):
            assert 0 <= z <= self.mod
            for i, name in enumerate(slots):
                w[name] = (z >> i) & 1
        for name, a, b, xor in self.gates:
            u, v = signed(w, a), signed(w, b)
            w[name] = (u ^ v) if xor else (u | v)
        assert len(w) == self.B
        return w

    def witness(self, x, t):
        h = self.h
        assert len(x) == len(t) == h and not set(x + t) - {0, 1, 2}
        p = [int(any(x))] * h
        if any(x):
            flow = fill(
                h, self.edges, self.mod, next(i for i, z in enumerate(x) if z), p
            )
        else:
            if 2 in t or not valid(dict(enumerate(t, 1)), self.rows):
                return False
            flow = [0] * len(self.edges)
        w = self.evaluate(x, t, p, flow)
        assert valid(w, self.cnf)
        assert [
            next(i for i, r in enumerate(a) if signed(w, r)) for a in self.trits
        ] == x + t
        return w

    def matrix(self):
        # The complement of each first digit comes AFTER the second digit.
        n = self.B
        positive = [{abs(x) - 1 + n * (x < 0) for x in row} for row in self.cnf]
        dual = [{i, n + i} for i in range(n)]
        sensors = [(len(self.cnf) + a - 1, b - 1) for a, b in self.digits]
        return (
            2 * n,
            [1] * (len(positive) + n) + [-1] * n,
            positive + dual + dual,
            sensors,
        )

    def solve(self, pins, selector=None):
        """pins use indices 0..H-1 for x and H..2H-1 for t."""
        h = self.h
        assert set(pins) <= set(range(2 * h)) and not set(pins.values()) - {0, 1, 2}
        x = [pins.get(i, 1) for i in range(h)]
        t = [pins.get(h + i, 0) for i in range(h)]
        if any(x):
            return self.witness(x, t)
        if 2 in t or any(not row for row in self.rows):
            return False
        fixed = [(i + 1) * (2 * t[i] - 1) for i in range(h) if h + i in pins]
        if all(h + i in pins for i in range(h)):
            return self.witness(x, t)
        if all(len(row) <= 2 for row in self.rows):
            yes = solve_binary(h, [(row[0], row[-1]) for row in self.rows], fixed)
            if yes is None:
                return False
            t = [int(i in yes) for i in range(1, h + 1)]
        elif selector is None:
            return
        else:
            out = selector(h, self.rows, fixed)
            if out is None or out is False:
                return out
            t = list(out)
            assert all(t[i] == pins[h + i] for i in range(h) if h + i in pins)
        w = self.witness(x, t)
        assert w
        return w


def candidates(P):
    """From an ordered matrix and observed physical readings to the source."""
    if P.fixed or P.B % 2:
        return
    n = P.B // 2
    if not P.signs or len(P.rows) < 2 * n:
        return
    count = len(P.rows) - 2 * n
    if P.signs != [1] * (count + n) + [-1] * n:
        return
    for s in range(1, isqrt(n // 10) + 1):
        h = 2 * s * s
        if h > count:
            break
        # Only the first H positive rows depend on the source.
        F = []
        for i, g in enumerate(P.rows[:h]):
            if 4 * h + i not in g:
                break
            r = []
            for c in g - {4 * h + i}:
                a = c % n
                if a % 2 or not 2 * h <= a < 4 * h:
                    break
                r.append((a // 2 - h + 1) * (1 if c < n else -1))
            else:
                if len(r) <= 3:
                    F.append(r)
                    continue
            break
        else:
            M = Model(s, F)
            if M.B == n:
                yield M, count - len(M.cnf)


def recognize(P):
    for M, extra in candidates(P):
        if extra:
            continue
        B, S, R, _ = M.matrix()
        if (B, S, R) != (P.B, P.signs, P.rows):
            continue
        pins = {}
        for a, b, v in P.observed:
            if a % 2 or b != a + 1 or a >= 4 * M.h or a // 2 in pins:
                return
            pins[a // 2] = v
        return M, pins


def read(D, selector=None):
    raw = recover(D)
    if raw is None:
        return
    match = recognize(raw.program)
    if not match:
        return
    M, pins = match
    w = M.solve(pins, selector)
    if not w:
        return w
    return raw.lift(
        [w[i] for i in range(1, M.B + 1)] + [1 - w[i] for i in range(1, M.B + 1)]
    )


def proper(rows, w):
    """Put one helper on a four-literal row and pad shorter rows."""
    x = w.copy()
    D = []
    last = len(w)
    for r in rows:
        row = tuple(dict.fromkeys(r))
        if any(-u in row for u in row):
            continue
        if len(row) == 4:
            a, b, c, d = row
            last += 1
            x[last] = int(not (signed(w, a) or signed(w, b)))
            D.extend(((a, b, last), (-last, c, d)))
        elif len(row) == 3:
            D.append(row)
        else:
            assert len(row) in (1, 2)
            z = 3 - len(row)
            new = list(range(last + 1, last + 1 + z))
            last += z
            x.update(dict.fromkeys(new, 0))
            for ss in product((-1, 1), repeat=z):
                D.append(row + tuple(j * u for j, u in zip(new, ss, strict=True)))
    return D, x
