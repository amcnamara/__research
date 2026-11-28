"""Exact literal-rail sums, conditional dual recursion, and cubic transpose checks."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import cosh, exp, isclose, log, prod

from mean_cut_of_uniform_perfect_words import cut, logical_graph


@dataclass(frozen=True)
class Jet:
    value: Q
    derivative: Q = Q(0)

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Jet) else Jet(Q(x))

    def __add__(self, other):
        other = self.coerce(other)
        return Jet(self.value + other.value, self.derivative + other.derivative)

    __radd__ = __add__

    def __mul__(self, other):
        other = self.coerce(other)
        return Jet(self.value * other.value,
                   self.value * other.derivative + self.derivative * other.value)

    __rmul__ = __mul__

    def __pow__(self, power):
        if not power:
            return Jet(Q(1))
        return Jet(self.value ** power,
                   power * self.value ** (power - 1) * self.derivative)

    def __truediv__(self, other):
        return self * self.coerce(other) ** -1


def site_tables(clauses, x):
    # x=e^beta, with derivative taken in beta.
    z = Jet(x, x)
    triangle_scale = (1 + 3*z**2) / 4
    a = (z**2 + (-1)) / (1 + 3*z**2)
    scale = triangle_scale ** len(clauses)
    ports = defaultdict(list)
    for c, row in enumerate(clauses):
        for literal in row:
            ports[abs(literal)].append((c, literal > 0))
    factors = {}
    for i, incidences in ports.items():
        degree = len(incidences)
        rail_weight = z ** (2 * degree)
        scale *= 2 * (1 + rail_weight)
        rail_correlation = (1 + (-1)*rail_weight) / (1 + rail_weight)
        table = {}
        for h in product((-1, 1), repeat=degree):
            total = Jet(Q(1))
            for size in range(2, degree+1, 2):
                for subset in combinations(range(degree), size):
                    # For even size, the rail moment is 1 when each rail
                    # appears evenly and is their correlation otherwise.
                    odd = sum(incidences[j][1] for j in subset) % 2
                    moment = rail_correlation if odd else 1
                    total += moment * ((-1)*a)**(size//2) * prod(h[j] for j in subset)
            table[h] = total
        factors[i] = (tuple(c for c, _ in incidences), table)
    return scale, factors


def weight(factors, signs):
    return prod(table[tuple(signs[c] for c in scope)] for scope, table in factors.values())


def normalization(clauses, x):
    scale, factors = site_tables(clauses, x)
    m = len(clauses)
    exact = scale * sum(weight(factors, h) for h in product((-1, 1), repeat=m)) / 2**m
    n = len(factors)
    edges = logical_graph(n, clauses)
    counts = Counter(cut(s, edges) for s in range(1 << (2*n)))
    direct = sum(number * Jet(x, x)**k for k, number in counts.items())
    assert exact == direct
    physical = Q(8, 13) + exact.derivative / (91*m*exact.value)
    assert Q(8, 13) <= physical <= Q(5, 7)
    return factors


def pair_graph(factors, n):
    graph = [defaultdict(float) for _ in range(n)]
    for scope, table in factors.values():
        assert len(scope) <= 3
        logs = {s: log(outputs.value) for s, outputs in table.items()}
        const = sum(logs.values()) / len(logs)
        local = {}
        for j, k in combinations(range(len(scope)), 2):
            coupling = sum(s[j]*s[k]*y for s, y in logs.items()) / len(logs)
            graph[scope[j]][scope[k]] += coupling
            graph[scope[k]][scope[j]] += coupling
            local[j, k] = coupling
        for s, y in logs.items():
            assert abs(y - const - sum(J*s[j]*s[k] for (j, k), J in local.items())) < 1e-12
    return graph


def cavity(graph, fields, live, v, depth):
    if depth == 0:
        return 0.
    neighbors = sorted(live.intersection(graph[v]))
    total = 2 * fields[v]
    for j, u in enumerate(neighbors):
        shifted = fields.copy()
        for k, w in enumerate(neighbors):
            if k != j:
                shifted[w] += graph[v][w] * (1 if k < j else -1)
        child = cavity(graph, shifted, live - {v}, u, depth-1)
        coupling = graph[v][u]
        total += log(cosh(child/2+coupling) / cosh(child/2-coupling))
    return total


def pinned_queries(factors, n):
    graph = pair_graph(factors, n)
    words = {s: weight(factors, s).value for s in product((-1, 1), repeat=n)}
    queries = 0
    for pins in product((-1, 0, 1), repeat=n):
        live = {v for v in range(n) if not pins[v]}
        fields = [sum(J*pins[u] for u, J in neighbors.items()) for neighbors in graph]
        totals = [Q(0)]*n
        normalization = Q(0)
        for s, w in words.items():
            if all(not p or s[i] == p for i, p in enumerate(pins)):
                normalization += w
                for v in live:
                    totals[v] += w * (s[v] == 1)
        for v in live:
            odds = cavity(graph, fields, live, v, len(live))
            assert isclose(1/(1+exp(-odds)), totals[v]/normalization, abs_tol=1e-12)
            queries += 1
    return queries


def exceptional_control():
    rows = [(1, 2, 3), (1, -2, 4), (1, 3, -4), (1, -3, 4)]
    x = Q(2)
    factors = normalization(rows, x)
    _, exceptional = factors[1]
    assert exceptional[(1,)*4].value < 0
    positive = {i: f for i, f in factors.items() if i != 1}
    signs = list(product((-1, 1), repeat=len(rows)))
    ratio = sum(weight(factors, h).value for h in signs) / sum(weight(positive, h).value for h in signs)
    assert ratio >= x ** -8
    return ratio


def transpose(rows):
    result = [[] for _ in rows]
    for c, row in enumerate(rows, 1):
        for lit in row:
            result[abs(lit)-1].append(c if lit > 0 else -c)
    return result


def violation_histogram(rows):
    count = Counter()
    for word in product((-1, 1), repeat=len(rows)):
        values = [[word[abs(lit)-1] * (1 if lit > 0 else -1) for lit in row] for row in rows]
        count[sum(a == b == c for a, b, c in values)] += 1
    return count


def transpose_controls():
    base = [tuple(i for i in range(1, 5) if i != j) for j in range(1, 5)]
    for mask in range(1 << 12):
        rows = [tuple(lit * (-1 if mask & (1 << (3*j+k)) else 1) for k, lit in enumerate(row))
                for j, row in enumerate(base)]
        assert violation_histogram(rows) == violation_histogram(transpose(rows))
    fano = [tuple((j+k) % 7 + 1 for k in (0, 1, 3)) for j in range(7)]
    counts = violation_histogram(fano)
    assert min(counts) == 1 and counts == violation_histogram(transpose(fano))
    return 2**12+1


def separated_walks():
    # Four marked triangles and a weak 12-step path between consecutive
    # marked vertices around a circle, including vertices of the same triangle.
    marked = set(range(12))
    graph = defaultdict(dict)
    def edge(v, w, activity):
        graph[v][w] = graph[w][v] = activity
    for v in range(0, 12, 3):
        for a, b in combinations(range(v, v+3), 2):
            edge(a, b, 1.)
    next_id = 12
    for v in sorted(marked):
        path = [v, *range(next_id, next_id+11), (v+1) % 12]
        next_id += 11
        for a, b in zip(path, path[1:]):
            edge(a, b, 1/3)
    checked = 0
    max_depth = 75
    for root in (0, 1, 6, 12, 18):
        layers = [0.]*(max_depth+1)
        def descend(v, seen, mass, touched):
            depth = len(seen)-1
            assert 12*touched <= 36+3*depth
            layers[depth] += mass
            if depth < max_depth:
                for w, activity in graph[v].items():
                    if w not in seen:
                        descend(w, seen | {w}, mass*activity, touched + (w in marked))
        descend(root, {root}, 1., int(root in marked))
        rate = (2/3)*4**(3/12)
        for k, value in enumerate(layers):
            assert value <= 96*rate**k + 1e-12
        checked += len(layers)
    return checked


if __name__ == "__main__":
    examples = [
        [(1, 2, 3), (-1, -2, -3)],
        [(1, 2, 3), (-1, 3, 4), (1, -2, -4)],
        [(1, -2, 3), (1, 2, 4), (-1, -3, 4), (-2, 3, -4)],
    ]
    queries = 0
    for rows in examples:
        for x in (Q(14, 13), Q(2), Q(14, 13)**18):
            queries += pinned_queries(normalization(rows, x), len(rows))
    print(f"9 exact rail normalizers and mean derivatives; {queries} pinned cavity marginals")
    print(f"negative four-port control, positive total correction {exceptional_control()}")
    print(f"{transpose_controls()} signed transpose histograms; {separated_walks()} path layers")
