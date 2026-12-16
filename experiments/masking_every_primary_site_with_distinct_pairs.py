"""Generate the four-mask clauses, using actual names for all intermediate sites.

The finite test mode supports smaller placements than the asymptotic
incidence proof. Rows, history and positions use one-based signed numbers.
"""

from itertools import combinations
from math import isqrt

from choosing_a_pair_without_finding_a_propagation_witness import parity


def schedule(n, tr, d, landmark, step):
    """Extra gates are described by the index whose sign changes."""
    out = set()
    for i in tr:
        j, k = sorted(set(tr) - {i})
        if i in ((d + 1) % n, (d + step) % n):
            if j not in ((d + 1) % n, (d + step) % n) and k not in (
                (d + 1) % n,
                (d + step) % n,
            ):
                return (j,)
            return ()
        if j % 2 == 0 and k == j + 1 and i == (d + j) % n:
            out.add(j)
    if len(T := [i for i in tr if i in landmark]) == 1:
        e, neg = landmark[T[0]]
        if ((d >> e) & 1) ^ neg:
            out.add(T[0])
    return tuple(sorted(out))


def placement(m):
    """One explicit padding choice for the proof, with an even total n.
    Primary indices t start at one, mask indices start at zero.
    """
    K = 64 * 65
    n = 2**28 * (m + 1)
    L = {}
    for e in range(n.bit_length()):
        for b in (0, 1):
            for _ in range(4 * K + 20):
                L[len(L)] = (e, b)
    pos = len(L)
    pairs = {t: (pos + 4 * t, pos + 4 * t + 2) for t in range(1, m + 1)}
    pos += 4 * m + 4
    T = {}
    for t in range(1, m + 1):
        for _ in range(K + 100):
            T[(pos, pos + 1, pos + 2), pos + 3] = t
            pos += 4
    Q = [tuple(range(i, i + 4)) for i in range(pos, pos + 400, 4)]
    assert pos + 400 < n // 10
    return n, pairs, T, Q, L, 65


def law(n, m, pairs, reserved, special, landmarks, step):
    """Yield abstract majority gates. The mask label is the formal
    linear form on the primary bits followed by n independent masks.
    """
    X = [1 << (m + i) for i in range(n)]
    left = {a: (t, b) for t, (a, b) in pairs.items()}
    for tr in combinations(range(n), 3):
        for d in range(n):
            if d in tr:
                continue
            if (tr, d) in reserved:
                a, b, c = tr
                p = 1 << (reserved[tr, d] - 1)
                yield "bind", (X[a] ^ p ^ X[d], X[b] ^ X[d], X[c] ^ X[d]), 0
            elif all(i in left for i in tr) and d in [left[i][1] for i in tr]:
                t = next(left[i][0] for i in tr if left[i][1] == d)
                D = X[d] ^ (1 << (t - 1))
                yield "twins", tuple(X[i] ^ (1 << (left[i][0] - 1)) ^ D for i in tr), 0
            else:
                base = tuple(X[i] ^ X[d] for i in tr)
                yield "ordinary", base, 0
                for idx in schedule(n, tr, d, landmarks, step):
                    yield "flip", base, 1 << tr.index(idx)
    for a, b, c, d in special:
        yield "test", (X[a], X[b], X[c] ^ X[d]), 0


class Matrix:
    def __init__(self, m, data, source=()):
        n, pairs, T, Q, L, step = data
        self.n, self.m = n, m
        self.F = list(source)
        forms = self.forms = {1 << t: t + 1 for t in range(m + n)}
        X = [1 << (m + i) for i in range(n)]
        W = list(X)

        def add(x, y):
            if (z := x ^ y) not in forms:
                assert z
                forms[z] = len(forms) + 1
                self.F.extend(parity((forms[x], forms[y], forms[z]), 0))
            return z

        for t, (a, b) in pairs.items():
            W.extend(add(X[i], 1 << (t - 1)) for i in (a, b))
        self.roots = tuple(forms[v] for v in W)
        for a, b in combinations(W, 2):
            add(a, b)
        for ((a, _, _), d), t in T.items():
            add(X[a] ^ X[d], 1 << (t - 1))
        self.gates = {}
        for tag, base, phase in law(n, m, pairs, T, Q, L, step):
            y = len(forms) + len(self.gates) + 1
            args = tuple(
                forms[v] * (1 - 2 * ((phase >> j) & 1)) for j, v in enumerate(base)
            )
            self.gates[y] = (tag, args)
            for a, b in combinations(args, 2):
                self.F.extend(((-a, -b, y), (a, b, -y)))
        self.N = len(forms) + len(self.gates)
        self.H = 2 * (isqrt((max(self.N, len(self.F)) - 1) // 2) + 1) ** 2
        self.A = [(-i, j) for i in range(self.N + 1, self.H + 1) for j in (1, 2)]
        self.A.append((-1, -2))

    def apply(self, word):
        w = {i: (word & v).bit_count() & 1 for v, i in self.forms.items()}
        w.update(
            {
                i: int(sum(w[abs(x)] ^ (x < 0) for x in args) >= 2)
                for i, (_, args) in self.gates.items()
            }
        )
        w.update(dict.fromkeys(range(self.N + 1, self.H + 1), 0))
        return w

    def columns(self):
        """Bit-parallel table before any optional source, with the key ban."""
        base = [p for p in range(1 << (self.m + self.n)) if (p & 3) != 3]
        allbits = (1 << len(base)) - 1
        W = {
            i: sum(((p & v).bit_count() & 1) << j for j, p in enumerate(base))
            for v, i in self.forms.items()
        }
        for i, (_, args) in self.gates.items():
            a, b, c = (W[abs(x)] ^ (allbits if x < 0 else 0) for x in args)
            W[i] = (a & b) | (b & c) | (a & c)
        return base, W
