"""Exhaustively price left-label quotients and the pairwise-intersection dummy bound."""

from collections import Counter
from itertools import product
from math import sqrt


def label_partitions():
    # A map to its representative is idempotent.
    return [p for p in product(range(3), repeat=3) if all(p[p[i]] == p[i] for i in range(3))]


def quotient_checks():
    signatures = (((0, 1), (1, 0), (1, 2), (2, 2)), ((0, 2), (1, 1), (2, 0)))
    ends = ((0, 1), (1, 2))
    tables = [{word: max(sum(x == y for x, y in zip(word, s)) for s in family)
               for word in product(range(3), repeat=2)} for family in signatures]
    options = label_partitions()
    count = 0
    strict = 0
    for parts in product(options, repeat=3):
        per_site = []
        for u, partition in enumerate(parts):
            prices = []
            for r in set(partition):
                price = 0
                for table, edge in zip(tables, ends):
                    if u in edge:
                        k = edge.index(u)
                        price += max(max(0, table[word] - table[tuple(r if pos == k else x
                                                                      for pos, x in enumerate(word))])
                                     for word in table if partition[word[k]] == r)
                prices.append(price)
            per_site.append(max(prices))
        h = sum(per_site)
        for word in product(*(set(p) for p in parts)):
            coarse = lift = 0
            for family, edge, table in zip(signatures, ends, tables):
                local = tuple(word[u] for u in edge)
                best = max(sum(parts[u][j] == word[u] for u, j in zip(edge, target))
                           for target in family)
                direct = max(value for a, value in table.items()
                             if tuple(parts[u][i] for u, i in zip(edge, a)) == local)
                assert best == direct
                coarse += best
                lift += table[local]
            assert 0 <= coarse - lift <= h
            strict += coarse > lift
            count += 1
    return count, strict


def decoration_test():
    old = [(0, 1), (1, 0), (1, 2), (2, 2)]
    maps = [tuple(2*j+h for j, h in zip(base, lifts)) for base in old
            for lifts in product(range(2), repeat=2)]
    score = lambda word, fam: max(sum(i == j for i, j in zip(word, row)) for row in fam)
    counts = [0, 0]
    for a in product(range(6), repeat=2):
        assert score(a, maps) == score(tuple(i//2 for i in a), old)
        for k in (0, 1):
            changed = tuple(x ^ int(i == k) for i, x in enumerate(a))
            assert score(a, maps) == score(changed, maps)
            counts[k] += 1
    return sum(counts)


def check_dummy():
    results = []
    for k in (3, 5):
        best = 0
        for right in product(range(k), repeat=k):
            # Choose each left row optimally and count the accepted incidences.
            by_row = [Counter((j + p*q) % k for q, j in enumerate(right)) for p in range(k)]
            counts = [max(row.values()) for row in by_row]
            assert sum(n*(n-1) for n in counts) <= k*(k-1)
            accepted = sum(counts)
            assert accepted/k**2 <= (1 + sqrt(4*k-3))/(2*k) + 1e-12
            best = max(best, accepted)
        results.append((k**k, best, k*k))
    return results


def check_joint_sections():
    # Three equations on a triangle. Flipping the last parity toggles perfection.
    checks = 0
    for defect in (0, 1):
        edges = ((0, 1, 0), (1, 2, 0), (2, 0, defect))
        best_price = len(edges)
        for section in product(product(range(2), repeat=2), repeat=3):
            price = sum(any(section[u][c] ^ section[v][d] != target
                            for c, d in product(range(2), repeat=2))
                        for u, v, target in edges)
            for coarse in product(range(2), repeat=3):
                loss = sum(section[u][coarse[u]] ^ section[v][coarse[v]] != target
                           for u, v, target in edges)
                assert loss <= price
                checks += 1
            best_price = min(best_price, price)
        assert best_price == defect
    return checks


if __name__ == "__main__":
    print("Coarse lifts, strictly positive losses, exact decoration changes:",
          *quotient_checks(), decoration_test())
    print("Field-grid right strategies, optimal acceptances, edges:", check_dummy())
    print("Two-class simultaneous section comparisons:", check_joint_sections())
