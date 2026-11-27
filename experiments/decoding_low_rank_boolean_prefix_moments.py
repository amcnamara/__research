"""Exact prefix extraction, noisy oracle controls, and an orthogonal-leaf control."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from random import Random


def coefficients(prefix):
    terms = {0: 1}
    for i, value in prefix:
        spin = (-1) ** value
        terms.update({mask | (1 << i): c * spin for mask, c in terms.items()})
    return {mask: F(c, len(terms)) for mask, c in terms.items()}


def tree(n, rows, moment, k, gamma, noise=F(0)):
    @lru_cache(None)
    def entry(mask):
        return moment(mask) + (noise if mask.bit_count() % 3 else -noise)

    leaves, words, visits = [], [], 0

    def search(prefix):
        nonlocal visits
        visits += 1
        terms = coefficients(prefix)
        p = sum(c * entry(mask) for mask, c in terms.items())
        if p <= 0 or (noise and p < F(1, 2 * 8**k)):
            return
        fixed = dict(prefix)
        majority = 0
        minorities = []
        for i in range(n):
            if i in fixed:
                majority |= fixed[i] << i
                continue
            signed = sum(c * entry(mask ^ (1 << i)) for mask, c in terms.items()) / p
            prob_one = max(F(0), min(F(1), (1 - signed) / 2))
            majority |= int(prob_one > F(1, 2)) << i
            minorities.append((min(prob_one, 1 - prob_one), i))
        loss = F(sum((majority & mask) == corner for mask, corner in rows), len(rows))
        if loss < gamma:
            words.append(majority)
            return
        if len(prefix) == k:
            leaves.append(prefix)
        elif minorities and max(minorities)[0] > 0:
            _, i = max(minorities)
            for b in (0, 1):
                search(prefix + ((i, b),))

    search(())
    return words, leaves, visits


def moment_law(weights):
    total = sum(weights.values())

    @lru_cache(None)
    def moment(mask):
        return F(sum(count * (-1) ** ((word & mask).bit_count() % 2)
                     for word, count in weights.items()), total)
    return moment


def main():
    random = Random(84171)
    verified = exercised = 0
    for trial in range(70):
        n, k = 6, 3
        support = random.sample(range(1 << n), 3 + trial % 3)
        weights = {x: random.randrange(1, 10) for x in support}
        rows = []
        for sites in combinations(range(n), 3):
            mask = sum(1 << i for i in sites)
            forbidden = set(z & mask for z in range(1 << n)) - set(z & mask for z in support)
            rows.extend((mask, corner) for corner in sorted(forbidden))
        random.shuffle(rows)
        rows = rows[:12]
        assert rows
        for noisy in (False, True):
            changed = dict(weights)
            if noisy:
                # Give a nonplanted word a small positive mass.
                changed = {x: 512 * v for x, v in weights.items()}
                other = next(i for i in range(1 << n) if i not in changed)
                changed[other] = 1
            law = moment_law(changed)
            words, _, visits = tree(n, rows, law, k, F(1, 8), F(1, 8**10) if noisy else F(0))
            assert words and all(8 * sum((word & m) == f for m, f in rows) < len(rows) for word in words)
            exercised += visits > 1
            verified += 1

    # At depth k an untouched one-hot triple still has forbidden majority 000.
    blocks, k = 6, 3
    rows = [(7 << (3 * j), 0) for j in range(blocks)]

    @lru_cache(None)
    def onehot(mask):
        value = F(1)
        for block, _ in rows:
            value *= F(3 - 2 * (mask & block).bit_count(), 3)
        return value

    words, leaves, _ = tree(3 * blocks, rows, onehot, k, F(1, 8))
    assert not words and len(leaves) == 1 << k
    polys = [coefficients(prefix) for prefix in leaves]
    masses = []
    for i, p in enumerate(polys):
        for j, q in enumerate(polys):
            inner = sum(cp * cq * onehot(a ^ b) for a, cp in p.items() for b, cq in q.items())
            if i == j:
                assert inner >= F(1, 3**k)
                masses.append(inner)
            else:
                assert inner == 0
    assert sum(masses) == 1
    assert exercised
    print(f"{verified} exact/noisy extraction runs; {exercised} required a split; "
          f"{len(leaves)} positive leaves and {len(leaves)**2} exact Gram entries at depth {k}")


if __name__ == "__main__":
    main()
