"""Exact controls for signed resampling, Gram row choice, and gauge contraction."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def transitions(rows, n):
    rings = defaultdict(list)
    for sites, target in rows:
        for i in sites:
            rings[tuple(v for v in sites if v != i)].append((i, target))
    chain = Counter()
    for options in rings.values():
        weight = F(1, 3 * len(rows) * len(options))
        for (i, a), (j, b) in product(options, repeat=2):
            chain[i, j, a ^ b] += weight
    pi = [sum(weight for (i, _, _), weight in chain.items() if i == u) for u in range(n)]
    assert sum(pi) == 1
    for (i, j, sign), weight in chain.items():
        assert weight == chain[j, i, sign]
    return chain, pi


def parity(word, sites):
    return sum(word >> i & 1 for i in sites) % 2


def check_transition(n, rows):
    chain, pi = transitions(rows, n)
    for i in range(n):
        assert pi[i] == F(sum(i in sites for sites, _ in rows), 3 * len(rows))
    for word in range(1 << n):
        error = F(sum(parity(word, sites) != target for sites, target in rows), len(rows))
        derived = sum(weight for (i, j, target), weight in chain.items()
                      if parity(word, (i, j)) != target)
        assert derived <= 2 * error
    return chain


def gram_trials(random):
    ties = 0
    small = 0
    for _ in range(500):
        n = random.randrange(3, 11)
        deg = [random.randrange(1, 11) for _ in range(n)]
        pi = [F(d, sum(deg)) for d in deg]
        unit = ((1, 0), (-1, 0), (0, 1), (0, -1), (F(3, 5), F(4, 5)),
                (F(4, 5), F(-3, 5)), (F(12, 13), F(5, 13)))
        signs = random.choices((-1, 1), k=n)
        vectors = [random.choice(unit) if random.randrange(6) == 0 else unit[0] for _ in range(n)]
        mean = [sum(pi[i] * vectors[i][k] for i in range(n)) for k in range(2)]
        h = 1 - sum(x * x for x in mean)
        gram = [[signs[i] * signs[j] * sum(x * y for x, y in zip(vectors[i], vectors[j]))
                 for j in range(n)] for i in range(n)]
        errors = []
        for row in gram:
            error = sum(p for s, v, p in zip(signs, row, pi) if (v >= 0) != (s > 0))
            errors.append(min(error, 1 - error))
        scores = [sum(p * v * v for p, v in zip(pi, row)) for row in gram]
        best = max(range(n), key=scores.__getitem__)
        assert scores[best] >= (1 - h) ** 2
        assert min(errors) <= h and errors[best] <= 3 * h
        small += 0 < h <= F(1, 6)
        ties += any(v == 0 for v in gram[best])
    assert ties and small
    return ties, small


def gauge_trials(random):
    for _ in range(120):
        n, components = 7, 4
        partition = random.choices(range(components), k=n)
        vote = random.randrange(1 << n)
        rows = [(tuple(random.sample(range(n), 3)), random.randrange(2)) for _ in range(20)]
        unary = defaultdict(list)
        triples = 0
        for sites, target in rows:
            multiplicity = Counter(partition[i] for i in sites)
            odd = [c for c, count in multiplicity.items() if count % 2]
            if len(odd) == 1:
                unary[odd[0]].append(target ^ parity(vote, sites))
            else:
                triples += 1
        def errors(orientations):
            word = vote ^ sum(((orientations >> c) & 1) << i for i, c in enumerate(partition))
            return sum(parity(word, sites) != target for sites, target in rows)
        majority = sum((2 * sum(bits) > len(bits)) << c for c, bits in unary.items())
        assert errors(majority) <= min(errors(x) for x in range(1 << components)) + triples


def main():
    random = Random(56139)
    words = 0
    for n in range(4, 9):
        scopes = list(combinations(range(n), 3))
        rows = [(sites, random.randrange(2)) for sites in scopes]
        chain = check_transition(n, rows)
        for i in range(n):
            for j in range(n):
                if i != j:
                    assert n * (chain[i, j, 0] + chain[i, j, 1]) == F(n - 3, (n - 1) * (n - 2))
        check_transition(n, rows + [(scopes[0], rows[0][1] ^ 1)])
        words += 2 * (1 << n)
    linear = [((0, 1, 2), 1), ((2, 3, 4), 0), ((0, 4, 5), 1)]
    assert all(i == j for i, j, _ in check_transition(6, linear))
    ties, small = gram_trials(random)
    gauge_trials(random)
    print(f"{words + 64} word/chain checks; 500 exact Gram trials ({ties} with zero pivot entries,"
          f" {small} at small positive variance); 120 gauge-majority controls")


if __name__ == "__main__":
    main()
