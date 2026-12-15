"""Recover a programmed clause matrix from signed rows and literal requests.

No name map, strip order, dimensions, sign sequence or choice of the two
reversals is supplied. Recognition and lifting are deterministic polynomial
procedures. Solving the recovered unrestricted Boolean formula is separate.
"""

from collections import Counter, defaultdict
from itertools import product
from math import gcd

import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_ternary_span_and_two_link_transport import graph, order, ports
from implication_pair_selection import solve_binary
from programming_a_single_ternary_strip_by_matching_requests import (
    close,
    design,
    evaluate,
    prescribe,
    values,
    verify,
)
from reading_a_ternary_arc_when_two_negative_links_cancel import crossed, reversals
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions


def slope(p):
    return (p[1] - p[0]) % 3


def arrangements(sides, E):
    """Map each canonical exterior edge to its input occurrence."""
    for cells in partitions(sides, E):
        count, data = frames(E, cells)
        if count != 1:
            continue
        H = {
            v: h
            for C, (_, _, K) in zip(cells, data, strict=True)
            for v, h in zip(C, K[2:] + K[:2], strict=True)
        }
        P = [p for _, p, _ in data]
        signs = {}
        for p in P:
            for e in p:
                u, v, _ = E[e]
                signs[e] = slope(H[u]) * slope(H[v]) * slope(f.perm(E, e)) % 3
        for g, h, _ in reversals(P, signs):
            swap = {g: h, h: g}
            pos = order([(swap.get(x, x), swap.get(y, y), z, w) for x, y, z, w in P])
            if pos is None:
                continue
            step, U = pos
            k, n = step - 1, len(P)
            if n % (6 * k) or gcd(step, n) != 2 or (k - 1) % (n // k):
                continue
            where = {e: i for i, (e, _) in enumerate(U)}
            if g not in where or h not in where:
                continue
            for z, t in ((g, h), (h, g)):
                start = (where[z] - step) % n
                if (where[t] - start - 3 * step) % n:
                    continue
                V = U[start:] + U[:start]
                yield k, [e for a, b in V for e in (b, a)]


def align(k, E, external):
    """Orient the squares. A rotation of the three colours per square remains."""
    n = len(external) // 2
    g, h = (2 * ((r * (k + 1)) % n) + 1 for r in (1, 3))
    B = crossed(graph(n, k + 1), g, h)
    fr = {}
    inside = []
    look = {(u, v): j for j, (u, v, _) in enumerate(E)}
    seen = set()
    for e in external:
        seen.add(e)
    for i in range(n):
        left = [E[external[2 * i + j]][0] for j in (0, 1)]
        right = [E[external[B[2 * i + j]]][1] for j in (0, 1)]
        cells = [look.get((u, v)) for u in left for v in right]
        if None in cells:
            return
        maps = f.normalize(E, cells)
        if maps is None:
            return
        for v, p in zip(right + left, maps, strict=True):
            if v in fr:
                return
            fr[v] = p
        inside.extend(cells)
        seen.update(cells)
    if len(seen) != 6 * n:
        return
    head = {e: i for i, e in enumerate(B)}
    charges = []
    for j, e in enumerate(external):
        a, b, _ = E[e]
        p = f.compose(fr[b], f.compose(f.perm(E, e), f.inv(fr[a])))
        if slope(p) != (2 if j in (g, h) else 1):
            return
        charges.append((p[2 * (j % 2)] - head[j] % 2) % 3)
    # Determine the row polarity from a four-edge difference. At the
    # second column of the first test only the middle shift is nonzero.
    signs = []
    for i in range(n // (6 * k)):
        j = 3 * k * i + 5 + k
        v = (1 + (k + 1) * j) % n
        z = (v + k + 1) % n
        s = (
            charges[2 * v]
            + charges[2 * z + 1]
            - charges[2 * v + 1]
            - charges[2 * ((v + k) % n)]
        ) % 3
        if not s:
            return
        signs.append(1 if s == 1 else -1)
    return B, fr, inside, charges, signs


def translate(B, charges, d, g, h):
    """Find shifts taking the received colours to the model at all ports."""
    links = [[] for _ in range(len(B) // 2)]
    for j, e in enumerate(B):
        s = -1 if e in (g, h) else 1
        b = (d[{g: h, h: g}.get(e, e)] - charges[e]) % 3
        links[e // 2].append((j // 2, s, b))
        links[j // 2].append((e // 2, s, -s * b))
    for root in range(3):
        queue = [0]
        shift = {0: root}
        for v in queue:
            for w, s, b in links[v]:
                x = (s * shift[v] + b) % 3
                if w not in shift:
                    shift[w] = x
                    queue.append(w)
                elif shift[w] != x:
                    break
            else:
                continue
            break
        else:
            if len(shift) == len(links):
                yield shift


def probe(shape, i, v):
    """Middle short link of the ninth column of test v in row i."""
    k, U, V, _, _, _ = shape
    return U[V[(3 * i + 1) * k + 5 + 18 * v + 8]][0]


def interpret(H, shape, signs):
    _, _, _, Q, _, gates = shape
    rows = []
    for row, s in zip(gates, signs, strict=True):
        rows.append(
            {j for j, (a, *_) in enumerate(row) if H.get(a) == (1 if s == 1 else 2)}
        )
    base = prescribe(gates, Q, signs, rows)
    if not base.items() <= H.items():
        return
    more = {group[-1]: j for j, group in enumerate(gates[-1])}
    fixed = {}
    observed = []
    probes = {}
    negative = {frozenset(row) for row, s in zip(rows, signs, strict=True) if s == -1}
    for i, row in enumerate(rows):
        if signs[i] == 1 and len(row) == 2 and frozenset(row) in negative:
            u, w = sorted(row)
            for v in range(u + 1, w):
                probes[probe(shape, i, v)] = (u, v)
    for e in sorted(H.keys() - base.keys()):
        if e in probes:
            observed.append((*probes[e], (1 - H[e]) % 3))
            continue
        if e not in more or H[e] == 0:
            return
        fixed[more[e]] = 2 - H[e]
    return rows, fixed, observed


class Program:
    def __init__(self, C, J, M, shape, signs, rows, fixed, observed, options):
        self.C, self.J, self.M, self.shape = C, J, M, shape
        self.signs, self.rows, self.fixed, self.options = signs, rows, fixed, options
        self.B = len(shape[-1][0])
        self.cnf = [
            tuple(s * (j + 1) for j in sorted(row))
            for s, row in zip(signs, rows, strict=True)
        ]
        self.cnf += [((2 * v - 1) * (j + 1),) for j, v in sorted(fixed.items())]
        self.observed = observed
        for i, j, z in observed:
            for u, v in product(range(2), repeat=2):
                if u + v != z:
                    self.cnf.append(((1 - 2 * u) * (i + 1), (1 - 2 * v) * (j + 1)))

    def lift(self, bits):
        if len(bits) != self.B or set(bits) - {0, 1}:
            return
        if not evaluate(bits, self.signs, self.rows):
            return
        if any(bits[j] != b for j, b in self.fixed.items()):
            return
        if any(bits[i] + bits[j] != z for i, j, z in self.observed):
            return
        k, U, V, Q, d, gates = self.shape
        X = prescribe(gates, Q, self.signs, self.rows) | values(gates, bits)
        assert close(V, U, k, d, X)
        return self.pack(X)

    def pack(self, X, patches=None):
        k, U, _, _, d, _ = self.shape
        selected = {self.options[j][(x + 2 * (j % 2)) % 3] for j, x in X.items()}
        for i, (x, y, z, t) in enumerate(ports(graph(len(U), k + 1))):
            key = ((X[x] + d[x]) % 3, (X[y] + d[y] + 1) % 3, X[z], (X[t] + 2) % 3)
            for a, u in enumerate(f.STATES[key]):
                selected.add(self.options[2 * len(U) + 4 * i + a][u])
        W = self.M.old_word(selected, pay=False)
        if patches:
            for name in selected & patches.keys():
                W.update(patches[name])
        verify(self.C, self.J, W)
        return W

    def solve(self, cap=10):
        """A small explicit control. None always means a refusal."""
        todo = sorted(set(range(self.B)) - self.fixed.keys())
        if len(todo) > cap:
            return
        for z in product((0, 1), repeat=len(todo)):
            res = self.fixed | dict(zip(todo, z, strict=True))
            W = self.lift([res[j] for j in range(self.B)])
            if W is not None:
                return W
        return False

    def binary(self):
        if any(not row for row in self.cnf):
            return False
        if any(len(row) > 2 for row in self.cnf):
            return
        yes = solve_binary(self.B, [(row[0], row[-1]) for row in self.cnf])
        if yes is None:
            return False
        return self.lift([int(i in yes) for i in range(1, self.B + 1)])


def decode(C, J):
    """Recognize signed prints up to renaming, polarity, and both clause orders."""
    if not J or not C:
        return
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return
    rare = {
        src.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (src, (b, m)) in enumerate(zip(M.source.cores, M.local, strict=True))
    }
    if not set(J) <= rare.keys() or len(set(J)) != len(J):
        return
    asked = {rare[j] for j in J}
    for T in (M.triples, [(b, a, x) for a, b, x in M.triples]):
        received = f.identify(T)
        if received is None:
            return
        sides, E = received
        for k, external in arrangements(sides, E):
            data = align(k, E, external)
            if data is None:
                continue
            B, fr, inside, charges, signs = data
            n = len(B) // 2
            fixed = {
                j
                for j, e in enumerate(external)
                if not asked.isdisjoint(E[e][2].values())
            }
            if len(fixed) != len(J):
                continue
            q = [2 * (((j + 1) * (k + 1)) % n) + 1 for j in range(k)]
            b = sum(e not in fixed for e in q) // 2
            if not b or 18 * b + 10 > k:
                continue
            shape = design(b, signs)
            if shape[0] != k:
                continue
            _, _, _, Q, d, _ = shape
            for shift in translate(B, charges, d, Q[0], Q[2]):
                options = []
                H = {}
                for j, e in enumerate(external + inside):
                    v, _, p = E[e]
                    cell = j // 2 if j < 2 * n else (j - 2 * n) // 4
                    out = [0] * 3
                    for (x, _), name in p.items():
                        z = (fr[v][x] + shift[cell]) % 3
                        out[z] = name
                        if name in asked:
                            H[j] = (z - 2 * (j % 2)) % 3
                    options.append(out)
                match = interpret(H, shape, signs)
                if match is not None:
                    rows, pins, observed = match
                    return Program(C, J, M, shape, signs, rows, pins, observed, options)


class Print:
    """Name change and reconstruction for an unannotated ternary CNF."""

    def __init__(self, D, program, names, unused):
        self.D, self.program, self.names, self.unused = D, program, names, unused

    def restore(self, W):
        if not W:
            return W
        X = {v: W[i] for v, i in self.names.items()}
        X.update(dict.fromkeys(self.unused, 0))
        assert all(any(X[abs(x)] == (x > 0) for x in row) for row in self.D)
        return X

    def lift(self, bits):
        return self.restore(self.program.lift(bits))

    def solve(self, cap=10):
        return self.restore(self.program.solve(cap))

    def binary(self):
        return self.restore(self.program.binary())


def recover(D):
    """Infer all requests from repeated supports even under signed renaming."""
    scopes = defaultdict(list)
    degrees = Counter()
    for row in D:
        s = tuple(sorted(map(abs, row)))
        if len(s) != 3 or len(set(s)) != 3 or not s[0]:
            return
        scopes[s].append(row)
        degrees.update(s)
    C, J, unused = [], [], set()
    for s, group in scopes.items():
        if len(group) != 4:
            C.extend(group)
            continue
        common = set.intersection(*(set(row) for row in group))
        if len(common) != 1 or len({frozenset(row) for row in group}) != 4:
            return
        key = common.pop()
        free = set(s) - {abs(key)}
        if degrees[abs(key)] <= 4 or any(degrees[v] != 4 for v in free):
            return
        J.append(key)
        unused.update(free)
    names = {v: i for i, v in enumerate(sorted(degrees.keys() - unused), 1)}

    def move(x):
        return names[x] if x > 0 else -names[-x]

    P = decode([tuple(map(move, row)) for row in C], list(map(move, J)))
    if P is not None:
        return Print(D, P, names, unused)
