"""Exact projections BEFORE all releases are fixed.

For a fixed number of original names, or even a logarithmic budget, the
running time is polynomial. More arbitrary affine questions on the marked
ternary links are allowed while the remaining large component can receive
a nonzero release. All earlier joint questions are charged on their union.
"""

from itertools import product

from lifting_arbitrary_partial_words_on_a_programmed_strip import Restrictions
from recovering_the_clause_matrix_of_a_single_ternary_strip import recover
from releasing_one_vertex_of_a_programmed_matching import fill, recognize, signed, valid


def pivots(n, rows):
    """A row is (dictionary of zero-based coefficients, right hand side)."""
    basis = {}
    for a, b in rows:
        w = [0] * n
        for j, c in a.items():
            w[j] = c % 3
        w.append(b % 3)
        for j in range(n):
            c = w[j]
            if not c:
                continue
            if j not in basis:
                basis[j] = [(c * t) % 3 for t in w]
                break
            w = [(u - c * v) % 3 for u, v in zip(w, basis[j], strict=True)]
        else:
            if w[-1]:
                return False
    return basis


def independent(n, rows):
    basis = pivots(n, rows)
    if basis is False:
        return False
    return [({i: z for i, z in enumerate(w[:-1]) if z}, w[-1]) for w in basis.values()]


def solve3(n, rows):
    basis = pivots(n, rows)
    if basis is False:
        return False
    z = [0] * n
    for j in sorted(basis, reverse=True):
        r = basis[j]
        z[j] = (r[-1] - sum(a * b for a, b in zip(r[:-1], z, strict=True))) % 3
    return z


def close_at(a):
    return [({i: 1}, x) for i, x in a.items()]


def affine(h, rows, required, free):
    """The zero-free projection is certified absent by checking every unit."""
    eqs = list(rows) + close_at(required)
    z = solve3(2 * h, eqs)
    if z is False:
        return False
    if any(z[i] for i in free):
        return z
    for j in sorted(free):
        z = solve3(2 * h, eqs + [({j: 1}, 1)])
        if z is not False:
            return z
    return None


def ordered(rows, pins, stage, stats=None, prefer=None):
    """Depth-first search on the path of digit positions, memoizing failed states."""
    clauses = []
    for c in rows:
        if any(abs(x) in pins and signed(pins, x) for x in c):
            continue
        a = [x for x in c if abs(x) not in pins]
        if not a:
            return False
        clauses.append(a)
    ids = sorted({abs(x) for a in clauses for x in a}, key=lambda v: (stage[v], v))
    n = len(ids)
    first = prefer or {}
    position = {v: i for i, v in enumerate(ids)}
    at = [[] for _ in ids]
    last = [i for i in range(n)]
    for a in clauses:
        t = max(position[abs(x)] for x in a)
        at[t].append(a)
        for x in a:
            i = position[abs(x)]
            last[i] = max(last[i], t)
    live = []
    before = []
    for i in range(n):
        before.append(live)
        live = [j for j in live + [i] if last[j] > i]
    if stats is not None:
        stats.append((n, max(map(len, before), default=0)))
    lost = [set() for _ in ids]
    w = pins.copy()
    stack = [0]
    while stack:
        i = len(stack) - 1
        if i == n:
            assert valid(w, rows)
            return w
        key = tuple(w[ids[j]] for j in before[i])
        if stack[-1] == 2 or key in lost[i]:
            lost[i].add(key)
            stack.pop()
            continue
        w[ids[i]] = stack[-1] ^ first.get(ids[i], 0)
        stack[-1] += 1
        if valid(w, at[i]):
            stack.append(0)
    return False


def largest(M, blocked):
    active = set(range(M.h)) - blocked
    best = set()
    while active:
        component = [min(active)]
        active.remove(component[0])
        for i in component:
            for e, _ in M.ports[i]:
                v = M.edges[e][0] ^ M.edges[e][1] ^ i
                if v in active:
                    active.remove(v)
                    component.append(v)
        if len(component) > len(best):
            best = set(component)
    return best


class Scopes:
    def __init__(self, M):
        self.M = M
        self.roots = {M.one: set()}
        self.stage = {}
        for j, (i, k) in enumerate(M.digits):
            for e in [i, k, *M.trits[j]]:
                self.roots[abs(e)] = {j % M.h}
        for j, x in enumerate(M.pay):
            self.roots[x] = {j}
        for e, group in enumerate(M.bits):
            for j, x in enumerate(group):
                self.stage[x] = j
                self.roots[x] = set(M.edges[e])
        b = M.width
        v = abs(M.trits[-1][-1]) + 1
        for j, t in enumerate(M.test):
            for i in range(v, t + 1):
                self.roots[i] = {j}
            for length in [b + 4] * 9 + [b + 1] * 2:
                for i in range(length):
                    for _ in range(5):
                        self.stage[v] = i
                        v += 1
            # Reduction gates are prefix ANDs and ORs, plus constantly many
            # final comparisons. Number them by the later input.
            while v <= t:
                z, x, y, _ = M.gates[v - M.one - 1]
                assert v == z
                self.stage[v] = max(self.stage[abs(x)], self.stage[abs(y)])
                v += 1
        assert len(self.roots) == M.B and v == M.B + 1

    def prepare(self, pins):
        M = self.M
        G = largest(M, {j for v in pins for j in self.roots[v]})
        S = set(range(M.h)) - G
        E = {e for j in S for e, _ in M.ports[j]}
        T = S | {abs(x) - 1 for j in S for x in M.rows[j]}
        return G, S, E, T

    def complete(self, pins, equations=(), stats=None, *, full=False):
        M, h = self.M, self.M.h
        if pins.get(M.one, 1) != 1:
            return False
        G, S, E, T = self.prepare(pins)
        equations = independent(2 * h, equations)
        if equations is False:
            return False
        free_rank = len(
            pivots(
                h,
                [({i: u for i, u in row.items() if i in G}, 0) for row, _ in equations],
            )
        )
        if free_rank >= len(G):
            if not full:
                return
            # Here H is bounded by the release rank plus a constant times
            # the number of selected inputs. Charge every vertex.
            G, S, E, T = set(), set(range(h)), set(range(len(M.edges))), set(range(h))
        return self.windows(
            pins,
            stats,
            G,
            S,
            E,
            T,
            lambda want: (
                affine(h, equations, want, G)
                if G
                else solve3(2 * h, equations + close_at(want))
            ),
        )

    def windows(self, pins, stats, G, S, E, T, choose):
        """Try all assignments off the large component.

        choose(want) returns all 2H trits or False. With a nonempty G
        its completion must have some nonzero release in G.
        """
        M, h = self.M, self.M.h
        exposed = sorted(S | {h + i for i in T})
        indices = {j for i in exposed for j in M.digits[i]}
        menu = sorted((indices | {M.pay[i] for i in S}) - pins.keys())
        windows = [M.cnf[c] for i in sorted(S) for c in M.windows[i]]
        for values in product(range(2), repeat=len(menu)):
            w = pins | dict(zip(menu, values, strict=True)) | {M.one: 1}
            if any(not valid(w, [M.cnf[j], M.cnf[h + j]]) for j in S):
                continue
            want = {i: w[M.digits[i][0]] + w[M.digits[i][1]] for i in exposed}
            if any(
                abs(x) in w and signed(w, x) != (z == v)
                for i, z in want.items()
                for v, x in enumerate(M.trits[i])
            ):
                continue
            answer = choose(want)
            if answer is False:
                continue
            assert answer is not None
            x, t = answer[:h], answer[h:]
            pay = [w.get(j, 1) for j in M.pay]
            # The digit circuit has a bounded number of live names per
            # vertex. A direct tree completion suffices in many tests.
            root = next((i for i in sorted(G or S) if x[i]), None)
            if root is None and any(pay):
                # By the total window bound, every divergence is zero.
                continue
            digits = {j: w[j] for j in indices}
            if any(not x[i] and not w.get(M.test[i], 1) for i in S):
                continue
            need = [p + 9 * (not w.get(M.test[i], 1)) for i, p in enumerate(pay)]
            flow = (
                fill(h, M.edges, M.mod, root, need)
                if root is not None
                else [0] * len(M.edges)
            )
            z = M.evaluate(x, t, pay, flow, digits)
            if not pins.items() <= z.items():
                result = ordered(windows, w, self.stage, stats, z)
                if result is False:
                    continue
                held = {
                    e: sum(result.get(v, 0) << i for i, v in enumerate(M.bits[e]))
                    for e in E
                }
                flow = (
                    fill(h, M.edges, M.mod, root, pay, held, component=G)
                    if G
                    else [held[j] for j in range(len(M.edges))]
                )
                z = M.evaluate(x, t, pay, flow, digits)
            assert pins.items() <= z.items() and valid(z, M.cnf)
            return z
        return False


def read(D, raw_bits, linear=(), *, full=False):
    """Solve on preactivation prints, without exposing the construction labels."""
    R = recover(D)
    if R is None:
        return
    data = recognize(R.program)
    if not data:
        return
    M, observed = data
    Q = Restrictions(R, raw_bits)
    ell = list(linear) + close_at(observed)
    L = Scopes(M)

    def candidate(rails):
        bits = {}
        for i, z in rails.items():
            v = i % M.B + 1
            b = z ^ int(i >= M.B)
            if bits.setdefault(v, b) != b:
                return False
        w = L.complete(bits, ell, full=full)
        if not w:
            return w
        u = [w[i] for i in range(1, M.B + 1)]
        return u + [1 - v for v in u]

    return Q.answer(candidate)
