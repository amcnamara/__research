"""Finite checks for the local LP lower bound and the strip outer approximation."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import random


def square(terms):
    result = Counter()
    for vertex, weight in terms:
        result[(vertex,)] += weight * weight
    for (x, wx), (y, wy) in combinations(terms, 2):
        result[tuple(sorted((x, y)))] += 2 * wx * wy
    return result


def product_key(x, y):
    return tuple(sorted((x, y)))


def value(coeffs, bits, product_bits=None):
    total = 0
    for key, coeff in coeffs.items():
        if len(key) == 1:
            bit = bits[key[0]]
        elif product_bits is None:
            bit = bits[key[0]] * bits[key[1]]
        else:
            bit = product_bits[key]
        total += coeff * bit
    return total


# Port order W,S,E,N, followed by center and its three internal carries.
def tile_checks(ports):
    w, s, e, n, u, p, q, t = ports
    gates = [(w, s, u, p), (w, u, n, q), (s, u, e, t)]
    return [square([(a, 1), (b, 1), (out, -1), (carry, -2)])
            for a, b, out, carry in gates]


def tile_bits(w, s):
    u = w ^ s
    return [w, s, w, s, u, w * s, w * u, s * u]


def disagreement(x, y):
    return Counter({(x,): 1, (y,): 1, product_key(x, y): -2})


def check_tile():
    charges = tile_checks(range(8))
    costs = defaultdict(list)
    for word in product(range(2), repeat=8):
        direct = [(word[a] + word[b] - word[out] - 2 * word[p]) ** 2
                  for a, b, out, p in [(0, 1, 4, 5), (0, 4, 3, 6), (1, 4, 2, 7)]]
        assert direct == [value(p, word) for p in charges]
        costs[word[:4]].append(sum(direct))
        assert (sum(direct) == 0) == (list(word) == tile_bits(*word[:2]))
    return {ports: min(values) for ports, values in costs.items()}


def check_two_by_two(min_cost):
    metrics = Counter()
    ports = list(min_cost)
    for a, b, c, d in product(ports, repeat=4):
        # Bottom row a,b and top row c,d.
        p = sum(min_cost[tile] for tile in (a, b, c, d))
        p += (a[2] != b[0]) + (c[2] != d[0]) + (a[3] != c[1]) + (b[3] != d[1])
        p += (a[0] != a[1]) + (d[0] != d[1]) + b[1] * (1 - b[0])
        for mask in (0, 1):
            linear = a[0] - mask * c[0]
            assert linear + 3 * p >= 0
            if p == 0:
                assert linear == (1 - mask * c[0]) ** 2 if a[0] else linear == 0
        metrics["ports"] += 1
        metrics["valid"] += p == 0
    assert metrics == {"ports": 65536, "valid": 3}
    return metrics["ports"]


class Crossbar:
    def __init__(self, size):
        self.size = size
        self.n = 8 * size * size
        self.tests = []
        self.all_products = set()
        self.raw = Counter()
        for i, j in product(range(size), repeat=2):
            ids = self.ids(i, j)
            w, s, e, n = ids[:4]
            tagged = [((i, j), check) for check in tile_checks(ids)]
            if j + 1 < size:
                tagged.append(((i,), disagreement(e, self.ids(i, j + 1)[0])))
            if i + 1 < size:
                tagged.append(((j,), disagreement(n, self.ids(i + 1, j)[1])))
            if i == j:
                tagged.append(((i,), disagreement(w, s)))
            if i == 0 and j:
                tagged.append(((0, j), Counter({(s,): 1, product_key(w, s): -1})))
            self.tests.extend(tagged)
            for _, check in tagged:
                self.raw.update(check)
                self.all_products.update(key for key in check if len(key) == 2)
        self.products = sorted(self.all_products)
        incident_weight = Counter()
        for pair in self.products:
            for endpoint in pair:
                incident_weight[endpoint] += abs(self.raw[pair])
        self.branch_weight = 1 + max(incident_weight.values())

    def ids(self, i, j):
        first = 8 * (self.size * i + j)
        return list(range(first, first + 8))

    def clean(self, b):
        return [bit for i, j in product(range(self.size), repeat=2)
                for bit in tile_bits(b[i], b[j])]

    def entry_check(self, bits, copies, pick, masks):
        actual = {key: (copies[x] if pick[2 * j] else bits[x]) *
                       (copies[y] if pick[2 * j + 1] else bits[y])
                  for j, key in enumerate(self.products) for x, y in [key]}
        bad_branches = [i for i in range(self.n) if bits[i] != copies[i]]
        nominal = 0
        damaged = set()
        for indices, test in self.tests:
            charge = value(test, bits)
            nominal += charge
            if charge:
                damaged.update(indices)
        for i in bad_branches:
            damaged.update(divmod(i // 8, self.size))
        physical = value(self.raw, bits, actual) + self.branch_weight * len(bad_branches)
        assert physical >= nominal + len(bad_branches)
        assert len(damaged) <= 2 * physical
        inputs = [bits[self.ids(i, 0)[0]] for i in range(self.size)]
        observations = {}
        for i, j in combinations(range(1, self.size), 2):
            w, s = self.ids(i, j)[:2]
            observations[i, j] = actual[product_key(w, s)]
            if i not in damaged and j not in damaged:
                assert observations[i, j] == inputs[i] * inputs[j]
        for mask in masks:
            selected = [i for i in range(1, self.size) if mask & (1 << (i - 1))]
            dot = sum(inputs[i] for i in selected)
            linear = inputs[0] - dot + 2 * sum(observations[p] for p in combinations(selected, 2))
            assert linear + 3 * physical >= 0
            if physical == 0:
                assert linear == ((1 - dot) ** 2 if inputs[0] else 0)
        return physical


def check_crossbars(rng):
    trials = exact = radial = 0
    for size in [3, 4, 7]:
        cross = Crossbar(size)
        words = range(1 << (size - 1))
        pick = [rng.randrange(2) for _ in range(2 * len(cross.products))]
        off = cross.clean([0] * size)
        assert cross.entry_check(off, off, pick, words) == 0
        for word in words:
            inputs = [1, *[(word >> i) & 1 for i in range(size - 1)]]
            bits = cross.clean(inputs)
            assert cross.entry_check(bits, bits, pick, words) == 0
            for mask in words:
                weighted_on = Fraction(1, 17)
                x = [a + weighted_on * (b - a) for a, b in zip([0] * size, inputs)]
                row = x[0] - sum(x[i + 1] for i in range(size - 1) if mask & (1 << i))
                for i, j in combinations(range(size - 1), 2):
                    if mask & (1 << i) and mask & (1 << j):
                        row += 2 * weighted_on * inputs[i + 1] * inputs[j + 1]
                assert row / weighted_on + 2 == (1 - (mask & word).bit_count()) ** 2 + 2
                radial += 1
            exact += 1
        for _ in range(90):
            inputs = [1, *[rng.randrange(2) for _ in range(size - 1)]]
            bits = cross.clean(inputs)
            for i in rng.sample(range(cross.n), rng.randrange(1, 9)):
                bits[i] ^= 1
            copies = bits.copy()
            for i in rng.sample(range(cross.n), rng.randrange(8)):
                copies[i] ^= 1
            cross.entry_check(bits, copies, pick, words)
            trials += 1
    return exact, radial, trials


def check_strips(rng):
    count = 0
    for k in (4, 5, 7):
        points = list(product(range(k), repeat=2))
        edges = [(u, v) for u, v in combinations(points, 2)
                 if abs(u[0] - v[0]) + abs(u[1] - v[1]) == 1]
        for width in range(2, k):
            perimeter = [(u, v) for u, v in edges if v[0] <= 2 and max(u[1], v[1]) <= width
                         and (u[0] == v[0] in (0, 2) or u[1] == v[1] in (0, width))]
            assert len(perimeter) == 2 * (width + 2)
            sign = {e: int(i == 0) for i, e in enumerate(perimeter)}
            for trial in range(4):
                anchor = {u: rng.randrange(2) if trial else 0 for u in points}
                epsilon = Fraction(1, rng.randrange(2, 17))
                singles = {u: (1 - epsilon) * x + epsilon / 2 for u, x in anchor.items()}
                expected = {e: (Fraction(1 - sign[e], 2) if e in sign else Fraction(1, 4))
                            for e in edges}
                integral = {e: anchor[e[0]] * anchor[e[1]] for e in edges}
                prescribed = {e: (1 - epsilon) * integral[e] + epsilon * expected[e] for e in edges}
                t = max([abs(singles[u] - anchor[u]) for u in points] +
                        [abs(prescribed[e] - integral[e]) for e in edges])
                if trial == 0:
                    distances = {e: singles[e[0]] + singles[e[1]] - 2 * prescribed[e]
                                 for e in perimeter}
                    violation = 2 * distances[perimeter[0]] - sum(distances.values())
                    assert violation == epsilon and t == epsilon / 2
                    assert violation / (4 * len(perimeter)) == t / (4 * (width + 2))
                accumulated = Counter()
                for offset in range(width):
                    def seam(edge):
                        u, v = edge
                        return u[1] != v[1] and u[1] % width == offset

                    adjacency = defaultdict(list)
                    for (u, v), parity in sign.items():
                        if not seam((u, v)):
                            adjacency[u].append((v, parity))
                            adjacency[v].append((u, parity))
                    # Choose a fair independent root bit for each signed component.
                    components = {}
                    for u in points:
                        if u in components:
                            continue
                        components[u] = (u, 0)
                        stack = [u]
                        while stack:
                            node = stack.pop()
                            root, x = components[node]
                            for v, parity in adjacency[node]:
                                expected_label = (root, x ^ parity)
                                if v in components:
                                    assert components[v] == expected_label
                                else:
                                    components[v] = expected_label
                                    stack.append(v)
                    for e in edges:
                        u, v = e
                        if seam(e):
                            actual = singles[u] * singles[v]
                        else:
                            a, p = components[u]
                            b, q = components[v]
                            edge_moment = (Fraction(int(p == q), 2) if a == b else Fraction(1, 4))
                            actual = (1 - epsilon) * integral[e] + epsilon * edge_moment
                            assert actual == prescribed[e]
                        accumulated[e] += actual / width
                error = max(abs(accumulated[e] - prescribed[e]) for e in edges)
                assert error <= 3 * t / width
                count += 1
    return count


if __name__ == "__main__":
    rng = random.Random(20261126)
    local = check_tile()
    ports = check_two_by_two(local)
    exact, radial, faults = check_crossbars(rng)
    strips = check_strips(rng)
    print(f"Tile words 256, 2x2 port words {ports}, selector-on lifts {exact}, "
          f"shifted radial slacks {radial}, damaged crossbars {faults}, strip mixtures {strips}")
