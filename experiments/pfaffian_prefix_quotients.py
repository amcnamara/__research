"""Weighted parity-port gadgets, source proof telescoping, and the ternary boundary."""

from collections import Counter, deque
from itertools import combinations
from random import Random

from cyclic_euler_norms import compile_cyclic
from cyclic_quotient_descent import binpow, divide, mul as binary_mul


def mul(a, b):
    # omega^2 = omega + 1
    doubles = (0, 2, 3, 1)
    return (a if b & 1 else 0) ^ (doubles[a] if b & 2 else 0)


def product(items):
    result = 1
    for a in items:
        result = mul(result, a)
    return result


def inverse(a):
    assert a
    return mul(a, a)


def total(items):
    result = 0
    for a in items:
        result ^= a
    return result


def pfaffian(matrix):
    a = [row[:] for row in matrix]
    value = 1
    for i in range(0, len(a), 2):
        j = next((j for j in range(i + 1, len(a)) if a[i][j]), None)
        if j is None:
            return 0
        a[i + 1], a[j] = a[j], a[i + 1]
        for row in a:
            row[i + 1], row[j] = row[j], row[i + 1]
        pivot = a[i][i + 1]
        value = mul(value, pivot)
        for u in range(i + 2, len(a)):
            for v in range(u + 1, len(a)):
                cross = mul(a[i][u], a[i + 1][v]) ^ mul(a[i][v], a[i + 1][u])
                a[u][v] ^= mul(inverse(pivot), cross)
                a[v][u] = a[u][v]
    return value


class Graph:
    def __init__(self):
        self.size = 0
        self.edges = {}

    def vertex(self):
        v = self.size
        self.size += 1
        return v

    def join(self, u, v, weight=1):
        assert u != v
        pair = tuple(sorted((u, v)))
        self.edges[pair] = self.edges.get(pair, 0) ^ weight

    def value(self, deleted=()):
        vertices = [i for i in range(self.size) if i not in deleted]
        if len(vertices) % 2:
            return 0
        a = [[self.edges.get(tuple(sorted((u, v))), 0) for u in vertices] for v in vertices]
        return pfaffian(a)

    def gadget(self, weights):
        r = len(weights).bit_length() - 1
        k = r + 1
        core = [self.vertex() for _ in range(k)]
        ports = [self.vertex() for _ in range(k)]
        for u, v in zip(core, ports):
            self.join(u, v)
        if not any(weights):
            self.vertex()
            self.vertex()
            return ports
        target = {a | ((a.bit_count() % 2) << r): w for a, w in enumerate(weights)}
        anchor = next(a for a, w in target.items() if w)
        norm = target[anchor]
        for i, j in combinations(range(k), 2):
            weight = mul(inverse(norm), target[anchor ^ (1 << i) ^ (1 << j)])
            self.join(core[i], core[j], weight)
        for i, port in enumerate(ports):
            if anchor >> i & 1:
                ports[i] = self.vertex()
                self.join(port, ports[i])
        if norm != 1:
            self.join(self.vertex(), self.vertex(), norm)
        return ports


def weights(table):
    result = [(table >> i) & 1 for i in range(8)]
    pairs = [i for i in range(4) if result[i] and result[7 ^ i]]
    if len(pairs) == 1:
        return None
    if len(pairs) == 3:
        for i, w in zip(pairs, (1, 2, 3)):
            result[i] = w
    return result


def delta(table):
    support = {i for i in range(8) if table >> i & 1}
    for a in support:
        for b in support:
            diff = [i for i in (1, 2, 4) if i & (a ^ b)]
            for i in diff:
                if a ^ i not in support and not any(a ^ i ^ j in support for j in diff if j != i):
                    return False
    return True


def check_tables():
    accepted = 0
    extra = set()
    for t in range(256):
        w = weights(t)
        if w is None:
            if delta(t):
                extra.add(t)
            continue
        accepted += 1
        graph = Graph()
        ports = graph.gadget(w)
        for a in range(16):
            target = 0 if a.bit_count() % 2 else w[a % 8]
            assert graph.value({port for i, port in enumerate(ports) if a >> i & 1}) == target
    assert accepted == 148
    assert extra == {sum(1 << (i ^ m) for i in range(8) if i.bit_count() != 1) for m in range(8)}

    start = (1 << 0) | (1 << 7)
    levels = {start: 0}
    todo = deque([start])
    while todo:
        t = todo.popleft()
        for mask in (1, 2, 4, 3, 5, 6):
            for pattern in range(8):
                if pattern & ~mask:
                    continue
                new = t
                for a in range(8):
                    if a & mask == pattern and t >> a & 1:
                        new ^= 1 << (a ^ mask)
                if new not in levels:
                    levels[new] = 1 + levels[t]
                    todo.append(new)
    assert sorted(Counter(levels.values()).items()) == list(enumerate((1, 6, 24, 58, 31)))
    assert set(levels) == {t for t in range(256) if sum((t >> i) & (t >> (7 ^ i)) & 1
                                                        for i in range(4)) % 2}
    return accepted, len(extra), len(levels)


def selector(a, point):
    return product(x ^ int(not (a >> i & 1)) for i, x in enumerate(point))


def direct(network, point):
    def value(a):
        val = selector(a, point)
        for scope, w in network:
            index = sum((a >> edge & 1) << i for i, edge in enumerate(scope))
            val = mul(val, w[index])
        return val
    return total(value(a) for a in range(1 << len(point)))


def assembled(network, point):
    graph = Graph()
    ends = [[] for _ in point]
    slack = []
    for scope, w in network:
        *ports, extra = graph.gadget(w)
        slack.append(extra)
        for i, p in zip(scope, ports):
            ends[i].append(p)
    for x, occurrence in zip(point, ends):
        if not occurrence:
            continue
        if len(occurrence) == 1:
            endpoint, extra = graph.gadget([1, 1])
            occurrence.append(endpoint)
            slack.append(extra)
        p, q = occurrence
        v, w = graph.vertex(), graph.vertex()
        graph.join(v, w, 1 ^ x)
        graph.join(v, p, x)
        graph.join(w, q)
    for u, v in combinations(slack, 2):
        graph.join(u, v)
    return graph.value()


def prefix_proof(network, point):
    prefactor = 1
    correction = 0
    for j, (scope, w) in enumerate(network):
        local = [point[i] for i in scope]
        e = [selector(a, local) for a in range(len(w))]
        pinned = []
        for a in range(len(w)):
            values = point[:]
            for k, edge in enumerate(scope):
                values[edge] = a >> k & 1
            pinned.append(direct(network[:j], values))
        u = total(mul(e[a], inverse(z)) for a, z in enumerate(w) if z)
        # Each rejected complete local word is a clause of the canonical CNF.
        defects = total(mul(e[a], pinned[a]) for a, z in enumerate(w) if not z)
        for a, s in enumerate(w):
            for b, t in enumerate(w):
                if not s or not t:
                    continue
                factor = product((inverse(s), t, pinned[b]))
                old = [mul(selector(a >> k, [x]), selector(b >> k, [x]))
                       for k, x in enumerate(local)]
                new = [selector(b >> k, [x]) if ((a ^ b) >> k & 1) == 0 else 0
                       for k, x in enumerate(local)]
                for k, x in enumerate(local):
                    defects ^= product([factor, mul(x, x) ^ x] + new[:k] + old[k + 1:])
        current, previous = assembled(network[:j + 1], point), direct(network[:j], point)
        assert current == direct(network[:j + 1], point)
        assert previous == mul(u, current) ^ defects
        correction ^= mul(prefactor, defects)
        prefactor = mul(prefactor, u)
    assert correction ^ mul(prefactor, current) == 1


def check_prefix():
    random = Random(1901)
    choices = [w for t in range(256) if (w := weights(t)) is not None]
    cases = []
    for row in ([0, 1], [1, 0], [1, 1]):
        cases.append([([0, 1, 2], weights(254)), ([0], row), ([1], [1, 0]), ([2], [1, 0])])
    scopes = [[0, 1, 2], [2, 3, 4], [4, 5, 0], [1, 3, 5]]
    for _ in range(16):
        cases.append([(s, random.choice(choices)) for s in scopes])
    outcomes = []
    for network in cases:
        n = 1 + max(i for scope, _ in network for i in scope)
        count = sum(bool(direct(network, [a >> i & 1 for i in range(n)])) for a in range(1 << n))
        outcomes.append(count)
        for _ in range(2):
            prefix_proof(network, [random.randrange(4) for _ in range(n)])
    assert {0, 1} <= set(outcomes) and max(outcomes) > 1
    return len(cases) * 2


def check_ce():
    f, length, d, _ = compile_cyclic(1, [[1], [-1]])
    B = (1 << length) | 1
    H = 1 ^ binpow(f, (1 << d) - 1, 1, binary_mul)
    b = sum(1 << ((length // 7) * j) for j in (1, 2, 4))

    def exact(numerator):
        val, remainder = divide(numerator, B)
        assert remainder == 0
        return val

    # Prefix weights omega*x and omega^2*(1+x). The binary source proof is
    # 1=(1+x)+(x^2+x)+x*x; combine its three independently obtained lifts.
    first = exact(binary_mul(H, 1 ^ b))
    second = exact(binary_mul(H, b))
    boolean = exact(binary_mul(b, b) ^ b)
    Q = first ^ binary_mul(H, boolean) ^ binary_mul(b, second)
    assert binary_mul(B, Q) == H


if __name__ == "__main__":
    good, residual, orbit = check_tables()
    checks = check_prefix()
    check_ce()
    print(f"{good} supported ternary lifts, {residual} residual delta-matroids, "
          f"{orbit} odd tables in one shear orbit, {checks} weighted network proofs, one full CE identity")
