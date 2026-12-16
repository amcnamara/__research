"""Any one genuine change by a bitwise map yields a short list of source words.

All names one-based. Build a two-robust source, protect the coordinates
needed for decoding, and optionally sign and shuffle the whole matrix.
"""

from itertools import combinations, pairwise, product
from math import isqrt

from choosing_a_pair_without_finding_a_propagation_witness import parity


def lit(w, p):
    return w[abs(p)] ^ (p < 0)


def valid(F, w):
    return all(any(lit(w, p) for p in row) for row in F)


class Robust:
    """Three XOR shares per source bit, private 9-to-3 chains per falsifier."""

    def __init__(self, m, G):
        self.m, self.G = m, G
        self.base = list(range(1, 3 * m + 1))
        self.chains = []
        self.J = set(self.base)
        self.rows = []
        count = 3 * m
        for r in G:
            assert len(r) == len(set(map(abs, r))) == 3 and max(map(abs, r)) <= m
            # For a positive literal, the bad parity is zero.
            for choices in product(range(4), repeat=3):
                L = []
                for p, u in zip(r, choices, strict=True):
                    x, y = u & 1, u >> 1
                    bits = x, y, x ^ y ^ (p < 0)
                    L.extend(
                        (3 * abs(p) - 2 + j) * (1 - 2 * t) for j, t in enumerate(bits)
                    )
                S = tuple(range(count + 1, count + 7))
                count += 6
                self.chains.append((tuple(L), S))
                self.rows.extend(chain_rows(L, S))
                # Four choices realize all combinations of bad first/last bits.
                if choices[0] < 2 and choices[1] == 0 and choices[2] < 2:
                    self.J.add(S[0])
        self.n = count

    def decode(self, w):
        return {i: w[3 * i - 2] ^ w[3 * i - 1] ^ w[3 * i] for i in range(1, self.m + 1)}

    def extend(self, word, forced=None):
        """Choose two requested primary bits with a genuine source assignment."""
        forced = forced or {}
        assert len(forced) <= 2 and valid(self.G, word)
        u = {i: b for i, b in forced.items() if i <= 3 * self.m}
        jobs = []
        for L, S in self.chains:
            # Conceptually the incoming state is 1 and the outgoing state 0.
            path = (
                [(0, 1)]
                + [(j, forced[p]) for j, p in enumerate(S, 1) if p in forced]
                + [(7, 0)]
            )
            if len(path) > 2:
                for (i, a), (j, b) in pairwise(path):
                    if a > b:
                        jobs.append(L[0 if i == 0 else i + 1 : 9 if j == 7 else j + 1])
        for B in jobs:
            p = next(p for p in B if abs(p) not in u)
            u[abs(p)] = int(p > 0)
        for i in range(1, self.m + 1):
            J = range(3 * i - 2, 3 * i + 1)
            rest = [p for p in J if p not in u]
            assert rest
            u.update(dict.fromkeys(rest, 0))
            u[rest[0]] = word[i] ^ u[3 * i - 2] ^ u[3 * i - 1] ^ u[3 * i]
        for L, S in self.chains:
            u.update(
                next(
                    dict(zip(S, b, strict=True))
                    for b in product((0, 1), repeat=6)
                    if all(forced.get(i, t) == t for i, t in zip(S, b, strict=True))
                    and valid(chain_rows(L, S), u | dict(zip(S, b, strict=True)))
                )
            )
        assert valid(self.rows, u) and self.decode(u) == word
        return u


def chain_rows(L, S):
    return (
        [(L[0], L[1], S[0])]
        + [(-S[i - 1], L[i + 1], S[i]) for i in range(1, 6)]
        + [(-S[5], L[7], L[8])]
    )


def majority(a, b, c, d):
    return [r for x, y in combinations((a, b, c), 2) for r in ((-x, -y, d), (x, y, -d))]


def dot(u, v):
    return (u & v).bit_count() & 1


class Seal:
    def __init__(self, n, J, F):
        self.n = n
        self.J = sorted(set(J))
        assert n >= 4 and len(self.J) >= 3 and all(1 <= i <= n for i in self.J)
        self.F = list(F)
        self.N = n
        self.gates = []
        self.read = {}
        self.masked = {}
        self.forms = {}

        def fresh(op, *inputs):
            self.N += 1
            self.gates.append((self.N, op, inputs))
            if op == "sum":
                self.F.extend(parity((*inputs, self.N), 0))
            if op == "maj":
                self.F.extend(majority(*inputs, self.N))
            return self.N

        def shifted(i, r):
            if (i, r) not in self.masked:
                self.masked[i, r] = fresh("sum", i, self.forms[r])
            return self.masked[i, r]

        J = set(self.J)
        edges = [
            (i, j) for i, j in combinations(range(1, n + 1), 2) if i in J or j in J
        ]
        self.k = len(edges).bit_length()
        assert self.k >= 2
        for r in range(1, 1 << self.k):
            e = r & -r
            self.forms[r] = (
                fresh("basis", r)
                if r == e
                else fresh("sum", self.forms[e], self.forms[e ^ r])
            )
        # Use a common mask for each unordered pair. The two or three
        # outputs are inequivalent even allowing complements.
        for r, (i, j) in enumerate(edges, 1):
            a, b, c = shifted(i, r), shifted(j, r), self.forms[r]
            z = fresh("maj", a, b, c)
            for x, y, d, e in ((i, j, a, b), (j, i, b, a)):
                if y not in J:
                    continue
                self.read[x, y, 0] = (z, r)
                self.read[x, y, 1] = (fresh("maj", -d, e, c), r)
        # Every basis mask can itself be the changed coordinate.
        self.triggers = list(range(1, n + 1))
        for l in range(self.k):
            t = 1 << l
            s = 1 << ((l + 1) % self.k)
            i = self.forms[t]
            self.triggers.append(i)
            for j in self.J:
                for b in (0, 1):
                    z = fresh(
                        "maj",
                        self.forms[t ^ s] * (1 - 2 * b),
                        shifted(j, s),
                        self.forms[s],
                    )
                    self.read[i, j, b] = (z, s)

    def apply(self, x, r):
        w = x.copy()
        for i, op, q in self.gates:
            if op == "basis":
                v = dot(r, q[0])
            elif op == "sum":
                v = w[q[0]] ^ w[q[1]]
            else:
                v = int(sum(lit(w, p) for p in q) >= 2)
            w[i] = v
        return w

    def guess(self, unary, i, b, r, s):
        """Assume old i=b and new i=1-b, old/new masks r,s.
        The map has a table of two output values per coordinate.
        """
        w = {}
        for j in self.J:
            if i == j:
                w[j] = 1 - b
            else:
                z, u = self.read[i, j, b]
                w[j] = unary[z][dot(r, u)] ^ dot(s, u)
        return w

    def extract(self, unary, original):
        for i, b, r, s in product(
            self.triggers, (0, 1), range(1 << self.k), range(1 << self.k)
        ):
            x = original.decode(self.guess(unary, i, b, r, s))
            if valid(original.G, x):
                return x


def pair_instance(D):
    """Two independent copies. Only a single final clause couples active bits."""
    N = D.N
    n = 2 * N
    Q = D.F + [tuple(p + (N if p > 0 else -N) for p in row) for row in D.F]
    m = isqrt((max(n, len(Q)) - 1) // 2) + 1
    H = 2 * m * m
    L = [(-w, v) for w in range(n + 1, H + 1) for v in (1, N + 1)]
    L.append((-1, -N - 1))
    return H, Q, L
