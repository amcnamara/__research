"""Independent exhaustive threshold comparison for degree-filtered T-join witnesses."""

import heapq
from itertools import combinations
from random import Random


class Moments:
    def __init__(self, bits, degree):
        self.terms = [sum(1 << i for i in group) for k in range(min(bits, degree) + 1)
                      for group in combinations(range(bits), k)]
        self.cache = {}

    def __call__(self, label):
        if label not in self.cache:
            self.cache[label] = sum(1 << i for i, mask in enumerate(self.terms)
                                    if label & mask == mask)
        return self.cache[label]


def insert(basis, value):
    while value:
        i = value.bit_length() - 1
        if i not in basis:
            basis[i] = value
            return True
        value ^= basis[i]
    return False


def prune(candidates, moments):
    basis = {}
    return [item for item in sorted(candidates) if insert(basis, moments(item[1]))]


def combine(left, right, moments):
    return prune(((c + d, a ^ b, f ^ g) for c, a, f in left for d, b, g in right), moments)


def walks(source, adjacency, moments):
    queue = [(0, source, 0, 0)]
    result = [[] for _ in adjacency]
    bases = [{} for _ in adjacency]
    while queue:
        cost, v, label, mask = heapq.heappop(queue)
        if insert(bases[v], moments(label)):
            result[v].append((cost, label, mask))
            for w, price, bit, i in adjacency[v]:
                heapq.heappush(queue, (cost + price, w, label ^ bit, mask ^ (1 << i)))
    return result


def representatives(n, edges, terminals, degree, moments):
    adjacency = [[] for _ in range(n)]
    for index, (u, v, cost, label) in enumerate(edges):
        adjacency[u].append((v, cost, label, index))
        if u != v:
            adjacency[v].append((u, cost, label, index))
    tables = [walks(v, adjacency, moments) for v in range(n)]
    start = [(0, 0, 0)]
    subsets = {0: start}
    for size in range(2, len(terminals) + 1, 2):
        for group in combinations(terminals, size):
            first, *others = group
            mask = sum(1 << v for v in group)
            candidates = []
            for other in others:
                rest = mask ^ (1 << first) ^ (1 << other)
                candidates += combine(subsets[rest], tables[first][other], moments)
            subsets[mask] = prune(candidates, moments)
    current = subsets[sum(1 << v for v in terminals)]
    cycles = prune([item for v in range(n) for item in tables[v][v]], moments)
    for _ in range(degree):
        current = combine(current, cycles, moments)
    return prune([(sum(c for i, (_, _, c, _) in enumerate(edges) if mask >> i & 1), label, mask)
                  for _, label, mask in current], moments)


def all_joins(edges, terminals):
    desired = sum(1 << v for v in terminals)
    words = []
    for mask in range(1 << len(edges)):
        cost = boundary = label = 0
        for i, (u, v, price, bit) in enumerate(edges):
            if mask >> i & 1:
                cost += price
                boundary ^= (1 << u) ^ (1 << v)
                label ^= bit
        if boundary == desired:
            words.append((cost, label, mask))
    return words


def check_contraction():
    # Forest 0-1-2 in one zero component; its extra internal edge becomes a loop.
    edges = [(0, 1, 0, 1), (1, 2, 0, 2), (0, 2, 0, 4), (0, 3, 2, 8),
             (2, 3, 3, 16), (2, 4, 1, 32), (3, 4, 0, 64), (3, 3, 0, 128)]
    # Contract only the first tree here; the proof permits continuing on edge 3-4.
    projection = [0, 0, 0, 1, 2]
    reduced = [(projection[u], projection[v], c, b) for u, v, c, b in edges[2:]]
    checks = 0
    for terminal_bits in range(1 << 5):
        T = [v for v in range(5) if terminal_bits >> v & 1]
        other = [j for j in range(3) if sum(projection[v] == j for v in T) % 2]
        original = all_joins(edges, T)
        by_rest = {m >> 2: (cost, m) for cost, _, m in original}
        quotient = all_joins(reduced, other)
        assert len(original) == len(by_rest) == len(quotient)
        for c, _, m in quotient:
            full = m << 2
            imbalance = terminal_bits
            for i, (u, v, _, _) in enumerate(edges):
                if full >> i & 1:
                    imbalance ^= (1 << u) ^ (1 << v)
            # Remove leaves 0 and 2 of the zero tree, uniquely forcing its two edges.
            full |= int(bool(imbalance & 1)) | (int(bool(imbalance & 4)) << 1)
            assert (c, full) == by_rest[m]
            checks += 1
    return checks


def main():
    rng = Random(6709231)
    thresholds = hits = verified = 0
    for _ in range(230):
        n, r = rng.randint(2, 7), rng.randint(1, 5)
        d = rng.choice((0, 1, 2, 2, 3))
        edges = [(rng.randrange(n), rng.randrange(n), rng.randrange(5), rng.randrange(1 << r))
                 for _ in range(rng.randrange(1, 12))]
        T = rng.sample(range(n), rng.randrange(n // 2 + 1) * 2)
        moment = Moments(r, d)
        exact = all_joins(edges, T)
        small = representatives(n, edges, T, d, moment)
        assert set(small) <= set(exact) and len(small) <= len(moment.terms)
        verified += len(small)
        for cap in sorted({-1} | {c for c, _, _ in exact}):
            basis = {}
            for c, label, _ in small:
                if c <= cap:
                    insert(basis, moment(label))
            assert all(not insert(basis, moment(label)) for c, label, _ in exact if c <= cap)
            thresholds += 1
        for _ in range(9):
            poly = rng.getrandbits(len(moment.terms))
            def best(words):
                return min((c for c, label, _ in words if (poly & moment(label)).bit_count() & 1),
                           default=None)
            assert best(small) == best(exact)
            hits += 1
    print("230 labelled graphs,", thresholds, "threshold spaces,", verified, "checked representatives,",
          hits, "polynomial optima,", check_contraction(), "forest lifts")


if __name__ == '__main__':
    main()
