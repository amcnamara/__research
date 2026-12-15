"""Binary sign test on any specified active arcs of a single alternating circuit."""

from itertools import combinations

from choosing_a_signed_arc_with_one_condition_on_six_terminals import read as acquire
from choosing_a_signed_arc_with_one_condition_on_six_terminals import positive
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions
import finding_a_cover_by_one_ternary_equation_per_square as f


def tour(P):
    mate = [{}, {}]
    for i, (x, y, z, t) in enumerate(P):
        for D, (a, b) in zip(mate, ((z, t), (x, y))):
            D[a] = i, b
            D[b] = i, a
    W, E = [], []
    start = a = P[0][0]
    while True:
        i, a = mate[len(E) % 2][a]
        W.append(i)
        E.append(a)
        if a == start:
            break
    if len(E) != 2 * len(P):
        return None
    return W, E


class Chords:
    def __init__(self, W, E):
        self.W, self.E = W, E
        self.n = len(E)
        assert self.n == len(set(E)) == len(W)
        self.ends = [[] for _ in range(self.n // 2)]
        self.back = [None] * self.n
        self.cross = [0] * (self.n // 2)
        for i, c in enumerate(W):
            self.ends[c].append(i)
        for c, (a, b) in enumerate(self.ends):
            assert (b - a) % 2
            self.back[a], self.back[b] = b, a
            for j in range(a + 1, b):
                self.cross[c] ^= 1 << W[j]

    def support(self, active, apart=None, pins=()):
        # Arc i follows visit i. Test one proposed set of arc IDs.
        W, E, N = self.W, self.E, self.n
        on = [int(e in active) for e in E]
        count = [on[i - 1] + on[i] for i in range(N)]
        D = 0
        for c, (a, b) in enumerate(self.ends):
            p, q = count[a], count[b]
            if p == q == 1 or p + q == 1:
                return None
            if min(p, q) > 0:
                D |= 1 << c
        phase = [0] * N
        block = [None] * N
        k = 0
        if any(on):
            start = next((i for i in range(N) if on[i] and not on[i - 1]), 0)
            for s in range(N):
                i = (s + start) % N
                if not on[i]:
                    continue
                if not on[i - 1] or not s:
                    k += 1
                block[i] = k - 1
        parity = 0
        for i, c in enumerate(W):
            parity ^= 1 - ((D >> c) & 1)
            phase[i] = parity
        assert parity == 0
        G = [[] for _ in range(k + 1)]

        def edge(i, j, h):
            G[i].append((j, h))
            G[j].append((i, h))

        for c, (a, b) in enumerate(self.ends):
            if D >> c & 1:
                t = (self.cross[c] & D).bit_count() % 2
                t ^= int(count[a] + count[b] == 3)
                edge(block[a if on[a] else a - 1], block[b if on[b] else b - 1], t)
        if apart is not None:
            i, j = map(E.index, apart)
            if not on[i] and not on[j]:
                return None
            if on[i] and on[j]:
                edge(block[i], block[j], 1 ^ phase[i] ^ phase[j])
        for a, x in pins:
            i = E.index(a)
            if on[i] != int(x != 0):
                return None
            if x:
                edge(k, block[i], phase[i] ^ (x - 1))
        q = {}
        for a in range(k, -1, -1):
            if a in q:
                continue
            q[a] = 0
            queue = [a]
            for b in queue:
                for c, h in G[b]:
                    if c in q:
                        if q[c] != (q[b] ^ h):
                            return None
                    else:
                        q[c] = q[b] ^ h
                        queue.append(c)
        return {
            e: 1 + (q[block[i]] ^ phase[i]) if on[i] else 0 for i, e in enumerate(E)
        }

    def intervals(self):
        # The two end chords must be precisely the odd vertices in D.
        N = self.n
        for i, a in enumerate(self.W):
            D = odd = 0
            for length in range(1, N):
                j = (i + length) % N
                if (self.back[j] - i) % N > length:
                    continue
                b = self.W[j]
                tail = self.cross[b] & D
                D |= 1 << b
                odd ^= tail | ((tail.bit_count() & 1) << b)
                if a != b and odd == ((1 << a) | (1 << b)):
                    yield i, length

    def patterns(self, runs):
        N = self.n
        if runs == 1:
            for i, length in self.intervals():
                yield set((self.E + self.E)[i : i + length])
            return
        all_arcs = set(self.E)
        for bounds in combinations(range(N), 2 * runs):
            if len({self.W[i] for i in bounds}) != 2 * runs:
                continue
            A = {e for i, j in zip(bounds[::2], bounds[1::2]) for e in self.E[i:j]}
            yield A
            yield all_arcs - A


def solve(P, e, g, v, log, limit=1, extras=()):
    if e == g:
        return False
    T = tour(P)
    if T is None:
        return None
    H = Chords(*T)
    for r in range(1, limit + 1):
        for k, S in enumerate(H.patterns(r)):
            if extras:
                for a in range(3):
                    pins = [(t, (x + a) % 3) for t, x in [(e, v), (g, 0), *extras]]
                    X = H.support(S, pins=pins)
                    if X is not None:
                        break
            else:
                X = H.support(S, (e, g))
            if X is None:
                continue
            scale = (X[e] - X[g]) * v % 3
            assert scale
            Y = {a: (x - X[g]) * scale % 3 for a, x in X.items()}
            assert all(
                (Y[x] + Y[y] - Y[z] - Y[t]) % 3 == 0 and (Y[x] == Y[y] or Y[z] == Y[t])
                for x, y, z, t in P
            )
            assert Y[e] == v and not Y[g]
            assert all(Y[t] == x for t, x in extras)
            log.append((r, k + 1, len(S), int(g in S)))
            return Y
    return None


def read(C, literal, log=None, limit=1):
    return acquire(C, literal, log, limit, backend=solve)


def joint(C, literals, log, limit=2):
    """Ask for several external readings. A failed search remains open."""
    try:
        model = f.RainbowSource(C)
    except ValueError:
        return None
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(model.source.cores, model.local))
    }
    if any(j not in rare for j in literals):
        return None
    graph = f.identify(model.triples, parallel=True)
    if not graph:
        return None
    sides, E = graph
    for cells in partitions(sides, E):
        num, D = frames(E, cells)
        if not num:
            continue
        for rows, center, H in positive(E, D, rare[literals[0]]):
            if H is None:
                continue
            P, sc, e, g, v = H
            where = {
                k: (j, (x - f.value(f.L(j + 1), center)) * sc[j] % 3)
                for j in sc
                for (x, _), k in E[j][2].items()
            }
            if any(rare[z] not in where for z in literals):
                continue
            extras = [where[rare[z]] for z in literals[1:]]
            X = solve(P, e, g, v, log, limit, extras)
            if not X:
                continue
            answer = f.plus(
                center, f.total(*(f.L(j + 1, sc[j] * x) for j, x in X.items()))
            )
            J = f.lift(E, D, rows, answer)
            assert all(rare[z] in J for z in literals)
            W = model.old_word(J, pay=False)
            assert all(W[abs(j)] == int(j > 0) for j in literals)
            assert all(any(W[abs(j)] == int(j > 0) for j in clause) for clause in C)
            return W
    return None
