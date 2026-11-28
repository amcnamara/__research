"""Conditional covariance in multi-center patches and independent sets of learned raw graphs."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

from sampler_local_views import joined_edges


def local_table(site, size, q, coupling):
    """Sum a gate-selector leaf and its native gate before attaching this pin to the tree."""
    table = []
    for pin in (0, 1):
        row = []
        for x in (0, 1):
            leaf = 0
            for gate in (0, 1):
                incoming = q * q + q
                if not x:
                    incoming = 2 * q if gate else q * q + 1
                opposite = q * q + 1 if x else q * q + q
                reward = 2 * q if gate else q + 1
                leaf += q ** (coupling * (pin == gate)) * reward * incoming * opposite
            weight = leaf * (1 if x and not pin else q) * (2 * q if pin else q + 1)
            # Wired selector edges and nonuniform strictly positive fields.
            if site in (0, size - 1) and pin:
                weight *= q**coupling
            row.append(weight * (1 + (site + x) % 3) * (1 + (site + 2 * pin) % 4))
        table.append(row)
    return table


def distances(graph, start):
    result = {start: 0}
    queue = deque([start])
    while queue:
        site = queue.popleft()
        for other in graph[site]:
            if other not in result:
                result[other] = result[site] + 1
                queue.append(other)
    return result


def check_patch(size, q, coupling, binary_tree):
    parents = [(i - 1) // 2 if binary_tree else i - 1 for i in range(1, size)]
    edges = list(zip(range(1, size), parents))
    graph = [[] for _ in range(size)]
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    table = [local_table(i, size, q, coupling) for i in range(size)]
    odds = Fraction(q ** (2 * coupling))
    floor = Fraction(1, 2)
    for adj, cells in zip(graph, table):
        cross = Fraction(cells[0][0] * cells[1][1], cells[0][1] * cells[1][0])
        assert cross >= q
        odds = min(odds, cross)
        for row in cells:
            floor = min(floor, Fraction(min(row), sum(row)))
        for x, ones in product(range(2), range(len(adj) + 1)):
            w = [cells[0][x] * q ** (coupling * (len(adj) - ones)),
                 cells[1][x] * q ** (coupling * ones)]
            floor = min(floor, Fraction(min(w), sum(w)))
    words = list(product(range(2), repeat=size))
    raw = [0] * len(words)
    for pins in words:
        bond = q ** (coupling * sum(pins[u] == pins[v] for u, v in edges))
        for j, word in enumerate(words):
            raw[j] += bond * prod(cells[p][x] for cells, p, x in zip(table, pins, word))
    checked = 0
    for u, v in combinations(range(size), 2):
        others = [i for i in range(size) if i not in (u, v)]
        length = distances(graph, u)[v] + 2
        gamma = floor * (1 - floor) * min(1, (odds - 1) * floor**2)**length
        for boundary in product((0, 1, None), repeat=len(others)):
            cells = [0] * 4
            for word, mass in zip(words, raw):
                if all(value is None or word[i] == value for i, value in zip(others, boundary)):
                    cells[2 * word[u] + word[v]] += mass
            covariance = Fraction(cells[0] * cells[3] - cells[1] * cells[2], sum(cells)**2)
            assert covariance >= gamma > 0
            checked += 1
    return checked


def independent_sets(graph):
    """Largest independent set on every induced vertex subset."""
    best = [0] * (1 << len(graph))
    hall = Fraction(1)
    for mask in range(1, len(best)):
        take = mask & -mask
        rest = mask ^ take
        with_site = take | best[rest & ~graph[take.bit_length() - 1]]
        best[mask] = max(best[rest], with_site, key=int.bit_count)
        hall = max(hall, Fraction(mask.bit_count(), best[mask].bit_count()))
    return best[-1], hall


def check_factorization(weights, free):
    n = (len(weights) - 1).bit_length()
    sites = [i for i in range(n) if free & (1 << i)]
    assert sites
    checked = 0
    for exterior in range(1 << n):
        if exterior & free:
            continue
        values = []
        marginal = [[0, 0] for _ in sites]
        for bits in product(range(2), repeat=len(sites)):
            word = exterior | sum(x << site for x, site in zip(bits, sites))
            weight = weights[word]
            values.append((bits, weight))
            for row, x in zip(marginal, bits):
                row[x] += weight
        total = sum(marginal[0])
        if total:
            for bits, weight in values:
                assert weight * total**(len(sites) - 1) == prod(row[x] for row, x in zip(marginal, bits))
                checked += 1
    return checked


def graph_controls():
    rng = Random(14493)
    n = 8
    count = atoms = 0
    for trial in range(240):
        graph = [0] * n
        factors = []
        colors = [rng.randrange(2) for _ in range(n)]
        for u, v in combinations(range(n), 2):
            mode = trial % 5
            if mode == 0:
                edge = colors[u] != colors[v]
            elif mode == 1:
                edge = u // 4 == v // 4
            else:
                edge = rng.randrange(4) < mode - 1
            if edge:
                graph[u] |= 1 << v
                graph[v] |= 1 << u
                factors.append((u, v, (2, rng.randrange(4), rng.randrange(4), 1)))
        independent, hall = independent_sets(graph)
        weights = [prod(cells[2 * ((word >> u) & 1) + ((word >> v) & 1)] for u, v, cells in factors)
                   for word in range(1 << n)]
        for b in (2, 4, 8):
            free = 0
            for start in range(0, n, b):
                selection = [1 << i for i in range(start, start + b) if independent & (1 << i)]
                if len(selection) >= 2:
                    free |= selection[0] | selection[1]
            groups = n // b
            retained = free.bit_count() // 2
            assert retained * (b - 1) >= n / hall - groups
            if b >= 2 * hall:
                assert retained >= groups / (2 * hall)
            if free:
                atoms += check_factorization(weights, free)
            count += 1
    return count, atoms


def clique_controls():
    checks = 0
    for b in (2, 3, 4, 7, 10, 16, 24):
        weight = [Fraction(b + 1, b) ** (comb(ones, 2) + comb(b - ones, 2)) for ones in range(b + 1)]
        partition = sum(comb(b, j) * w for j, w in enumerate(weight))
        if b <= 10:
            assert sum(weight[word.bit_count()] for word in range(1 << b)) == partition
        for fixed in range(b - 1):
            for ones in range(fixed + 1):
                future = b - 2 - fixed
                cells = [sum(comb(future, j) * weight[ones + x + y + j] for j in range(future + 1))
                         for x, y in product(range(2), repeat=2)]
                assert (cells[0] * cells[3] - cells[1] * cells[2]) * (128 * b) >= 3 * sum(cells)**2
                checks += 1
    for side in (8, 16, 24):
        n = 2 * side**2
        centers = set(range(0, 100 * (n // 100), 100))
        used = set(centers)
        matched = 0
        for u, v in joined_edges(side):
            if u not in used and v not in used:
                used.update((u, v))
                matched += 1
        assert 10 * matched >= n
        cut_prob = Fraction(sum(comb(matched, j) for j in range(n // 32 + 1)), 1 << matched)
        assert cut_prob <= Fraction(299, 300)**n
    return checks


if __name__ == "__main__":
    covariances = sum(check_patch(b, q, j, tree) for b in (3, 4, 6)
                      for q, j in ((3, 1), (5, 2)) for tree in (False, True))
    graphs, atoms = graph_controls()
    print(f"Checked {covariances:,} wired pair tables after pinning or summing other group members.")
    print(f"Checked {graphs} learned graph and scale cases and {atoms:,} conditional atoms with nonnegative factors.")
    print(f"Checked {clique_controls()} clique covariance floors and three physical-source matching tails.")
