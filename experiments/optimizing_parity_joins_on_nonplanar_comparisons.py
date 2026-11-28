"""Group-ring Pfaffians for native costs, including a nonplanar even optimum."""

from functools import cache
from heapq import heappop, heappush
from itertools import permutations
from random import Random

from learning_pfaffian_signs_on_actual_matchings import inv8, mul8
from optimizing_affine_nae_with_parity_constrained_joins import decorate, xor


@cache
def power(x, n):
    if not n:
        return 1
    t = power(x, n//2)
    return mul8(mul8(t, t), x if n % 2 else 1)


def interpolate(points):
    """Monomial coefficients from distinct scalar evaluations in GF(256)."""
    values = [0]*len(points)
    for i, (a, v) in enumerate(points):
        base = [1]
        denom = 1
        for j, (b, _) in enumerate(points):
            if i == j:
                continue
            denom = mul8(denom, a ^ b)
            base = [mul8(c, b) ^ (base[k-1] if k else 0) for k, c in enumerate(base)] + [base[-1]]
        c = mul8(v, inv8(denom))
        for k, u in enumerate(base):
            values[k] ^= mul8(c, u)
    return values


class Group:
    def __init__(self, h):
        self.size = 1 << h
        self.zero = (0,)*self.size
        self.one = self.term(0, 1)

    def term(self, label, weight):
        return tuple(weight if k == label else 0 for k in range(self.size))

    @staticmethod
    def add(a, b):
        return tuple(x ^ y for x, y in zip(a, b))

    @staticmethod
    def scale(c, a):
        return tuple(mul8(c, x) for x in a)

    @cache
    def mul(self, a, b):
        y = [0]*self.size
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    if v:
                        y[i ^ j] ^= mul8(u, v)
        return tuple(y)


def elimination(R, A, shift):
    n = len(A)
    M = [row.copy() for row in A]
    for i in range(0, n, 2):
        M[i][i+1] = M[i+1][i] = R.add(M[i][i+1], R.term(0, shift))
    ans = R.one
    for i in range(0, n, 2):
        k = next((j for j in range(i+1, n) if xor(M[i][j])), None)
        if k is None:
            return None
        if k != i+1:
            M[k], M[i+1] = M[i+1], M[k]
            for row in M:
                row[k], row[i+1] = row[i+1], row[k]
        pivot = M[i][i+1]
        ans = R.mul(ans, pivot)
        inv = R.scale(inv8(power(xor(pivot), 2)), pivot)
        js = [j for j in range(i+2, n) if M[i][j] != R.zero or M[i+1][j] != R.zero]
        for pos, j in enumerate(js):
            for k in js[pos+1:]:
                mixed = R.add(R.mul(M[i][j], M[i+1][k]), R.mul(M[i+1][j], M[i][k]))
                M[j][k] = M[k][j] = R.add(M[j][k], R.mul(inv, mixed))
    return ans


def pfaffian(R, A):
    v = elimination(R, A, 0)
    if v is not None:
        return v
    degree = len(A)//2
    points = []
    for t in range(1, 256):
        v = elimination(R, A, t)
        if v is not None:
            points.append((t, v))
            if len(points) == degree+1:
                break
    assert len(points) == degree+1
    return tuple(interpolate([(t, v[j]) for t, v in points])[0] for j in range(R.size))


class Join:
    def __init__(self, rotations, T, weights, labels, h):
        self.weights = weights
        self.labels = labels
        self.R = Group(h)
        self.impossible = any(not row and T >> v & 1 for v, row in enumerate(rotations))
        if not self.impossible:
            self.n, self.edges, self.connectors = decorate(rotations, T)
            self.impossible = bool(self.n % 2)

    def counts(self, acts, pins):
        max_energy = sum(c for e, c in enumerate(self.weights) if pins.get(e) != 0)
        if self.impossible:
            return [[0]*(max_energy+1) for _ in range(self.R.size)]
        forced = [k for k, e in self.connectors.items() if pins.get(e) == 1]
        removed = {u for k in forced for u in self.edges[k]}
        vs = {u: j for j, u in enumerate(v for v in range(self.n) if v not in removed)}
        fixed_weight = sum(self.weights[self.connectors[k]] for k in forced)
        fixed_label = xor(self.labels[self.connectors[k]] for k in forced)
        fixed_activity = 1
        for k in forced:
            fixed_activity = mul8(fixed_activity, acts[self.connectors[k]])
        points = [[] for _ in range(self.R.size)]
        for z in range(1, max_energy+2):
            M = [[self.R.zero]*len(vs) for _ in vs]
            for k, (u, v) in enumerate(self.edges):
                if u not in vs or v not in vs:
                    continue
                value = self.R.one
                if k in self.connectors:
                    e = self.connectors[k]
                    if pins.get(e) == 0:
                        continue
                    value = self.R.term(self.labels[e], mul8(acts[e], power(z, self.weights[e])))
                i, j = vs[u], vs[v]
                M[i][j] = M[j][i] = self.R.add(M[i][j], value)
            ys = pfaffian(self.R, M)
            scalar = mul8(fixed_activity, power(z, fixed_weight))
            for target in range(self.R.size):
                points[target].append((z, mul8(scalar, ys[target ^ fixed_label])))
        return [interpolate(p) for p in points]

    def recover(self, acts, target):
        polynomial = self.counts(acts, {})[target]
        cost = next(i for i, a in enumerate(polynomial) if a)
        pins = {}
        for i in range(len(acts)):
            pins[i] = 0
            branch = self.counts(acts, pins)[target]
            if cost >= len(branch) or not branch[cost]:
                pins[i] = 1
        return cost, sum(b << i for i, b in pins.items())


def shortest(graph, start):
    best = {start: (0, 0)}
    heap = [(0, start)]
    while heap:
        cost, u = heappop(heap)
        if cost != best[u][0]:
            continue
        for v, w, bits in graph[u]:
            new = cost+w
            if v not in best or new < best[v][0]:
                best[v] = (new, best[u][1]^bits)
                heappush(heap, (new, v))
    return best


def walk_oracle(rotations, boundary, costs, labels, h):
    k = 1 << h
    n = len(rotations)
    graph = [[] for _ in range(n*k)]
    ends = [[] for _ in costs]
    for v, inc in enumerate(rotations):
        for e in inc:
            ends[e].append(v)
    for e, (u, v) in enumerate(ends):
        for s in range(k):
            a, b = u*k+s, v*k+(s ^ labels[e])
            graph[a].append((b, costs[e], 1 << e))
            graph[b].append((a, costs[e], 1 << e))
    dist = [shortest(graph, v*k) for v in range(n)]
    closure = [[] for _ in range(k)]
    for s in range(1, k):
        possible = [values[v*k+s] for v, values in enumerate(dist) if v*k+s in values]
        if possible:
            c, w = min(possible)
            for a in range(k):
                closure[a].append((a^s, c, w))
    cycles = shortest(closure, 0)

    @cache
    def match(T, label):
        if not T:
            return cycles.get(label)
        u = (T & -T).bit_length()-1
        choices = []
        for v in range(u+1, n):
            if not T >> v & 1:
                continue
            for s in range(k):
                path = dist[u].get(v*k+s)
                if path is not None:
                    rem = match(T ^ (1 << u) ^ (1 << v), label^s)
                    if rem is not None:
                        choices.append((path[0]+rem[0], path[1]^rem[1]))
        return min(choices) if choices else None
    return [match(boundary, b) for b in range(k)]


def exhaustive(rotations, boundary, weights, labels, h, acts):
    m = len(weights)
    J = Join(rotations, boundary, weights, labels, h)
    masks = [xor(1 << i for i in inc) for inc in rotations]
    opt = [None]*(1 << h)
    for pins in ({}, {0: 0}, {0: 1}, {1: 1, 2: 0}):
        expected = [[0]*(1+sum(c for i, c in enumerate(weights) if pins.get(i) != 0))
                    for _ in range(1 << h)]
        for word in range(1 << m):
            if any((word >> i & 1) != b for i, b in pins.items()):
                continue
            if any((word & mask).bit_count() % 2 != (boundary >> i & 1)
                   for i, mask in enumerate(masks)):
                continue
            sel = [i for i in range(m) if word >> i & 1]
            a = 1
            for i in sel:
                a = mul8(a, acts[i])
            b = xor(labels[i] for i in sel)
            cost = sum(weights[i] for i in sel)
            expected[b][cost] ^= a
            if not pins and (opt[b] is None or opt[b] > cost):
                opt[b] = cost
        assert J.counts(acts, pins) == expected
    for b, ans in enumerate(walk_oracle(rotations, boundary, weights, labels, h)):
        if ans is None:
            assert opt[b] is None
            continue
        c, w = ans
        assert c == opt[b] == sum(weights[i] for i in range(m) if w >> i & 1)
        assert xor(labels[i] for i in range(m) if w >> i & 1) == b
        assert all((w&mask).bit_count() % 2 == (boundary >> i & 1) for i, mask in enumerate(masks))
    return 4*(1 << h)


def nonplanar():
    p = 3
    rows = [list(range(i*p, (i+1)*p)) for i in range(p)]
    cols = [list(range(j, p*p, p)) for j in range(p)]
    labels = [int(i//p < 2 and i%p < 2) for i in range(p*p)]
    J = Join(rows+cols, (1 << (2*p))-1, [1]*(p*p), labels, 1)
    matchings = [sum(1 << (i*p+j) for i, j in enumerate(perm)) for perm in permutations(range(p))
                 if sum(int(i < 2 and j < 2) for i, j in enumerate(perm)) % 2 == 1]
    assert len(matchings) == 4 and not J.counts([1]*(p*p), {})[1][p]
    rng = Random(9153)
    cost, word = J.recover([rng.randrange(1, 256) for _ in labels], 1)
    assert cost == p and word in matchings
    native_loss = sum(len({1 ^ (word >> e & 1), 0, 0}) == 1 for e in range(p*p))
    assert native_loss == cost
    return len(matchings)


if __name__ == "__main__":
    rng = Random(7112)
    controls = 0
    # Parallel edges 0 and 1, a loop, and a zero cost.
    rot = [[0, 1, 3], [1, 0, 2], [2, 3, 4, 4]]
    for T in (0, 3, 5, 6):
        controls += exhaustive(rot, T, [0, 2, 1, 2, 1], [1, 1, 2, 0, 3], 2,
                               [rng.randrange(1, 256) for _ in range(5)])
    assert Join([[]], 1, [], [], 0).counts([], {}) == [[0]]
    assert Join([[]], 0, [], [], 0).counts([], {}) == [[1]]
    print(f"{controls} weighted pinned sector polynomials; K3,3 verified an optimum "
          f"native word among {nonplanar()} solutions whose unweighted parity vanishes.")
