"""Check the noisy cycle predictor on the original typed Not-2 clauses."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random


def full_affine_hull(points):
    origin = points[0]
    pivots = {}
    for point in points:
        mask = sum((u != v) << j for j, (u, v) in enumerate(zip(origin, point, strict=True)))
        while mask:
            bit = mask.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = mask
                break
            mask ^= pivots[bit]
    return len(pivots) == len(origin)


def rejected(word, signs):
    return sum(a*b < 0 for a, b in zip(word, signs, strict=True)) == 2


def local_signs(corrupt, rng):
    """Find a signed square with both left bits unconstrained by its raw support."""
    scopes = ((0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 5, 2))
    choices = [p for p in product((-1, 1), repeat=3) if prod(p) == -1]
    for _ in range(500):
        signs = [rng.choice(choices) for _ in scopes]
        if corrupt:
            signs[0] = (1, 1, 1)
        passing = [x for x in product((-1, 1), repeat=6)
                   if not any(rejected(tuple(x[i] for i in s), literal)
                              for s, literal in zip(scopes, signs, strict=True))]
        if full_affine_hull(passing) and len({x[:2] for x in passing}) == 4:
            return signs
    raise AssertionError("could not find full local affine hull")


def main():
    n = 11
    rng = Random(1190)
    planted_left = [rng.choice((-1, 1)) for _ in range(n)]
    planted_right = {0: 1}
    comparison = {}
    blocks = []
    left_occurrences = Counter()
    start = 0
    for i in range(n):
        for shift in range(1, 6):
            j = (i+shift) % n
            fresh = len(planted_right)
            sites = (start, fresh, fresh+1, fresh+2)
            for site in sites[1:]:
                planted_right[site] = rng.choice((-1, 1))
            square = []
            for edge, literal in enumerate(local_signs(not blocks, rng)):
                color = i if edge < 3 else j
                a, b = sites[edge], sites[(edge+1) % 4]
                gauges = (planted_left[color], planted_right[a], planted_right[b])
                signed = tuple(v*g for v, g in zip(literal, gauges, strict=True))
                square.append((color, a, b, signed, -prod(signed)))
                left_occurrences[color] += 1
            label = prod(row[-1] for row in square)
            comparison[i, j] = comparison[j, i] = label
            blocks.append(square)
            start = sites[-1]
    assert set(left_occurrences.values()) == {20}
    errors = sum(planted_left[u]*planted_left[v] != s for (u, v), s in comparison.items() if u < v)
    assert errors == 1
    for square in blocks:
        for t, a, b, literal, target in square:
            assert not rejected((planted_left[t], planted_right[a], planted_right[b]), literal)
    eta = Fraction(1, 220)
    kappa, gap = 4, Fraction(11, 10)
    assert eta + 4*kappa*eta/gap < Fraction(3, 10)**2
    best_loss = len(blocks)
    good_roots = 0
    for root in range(n):
        columns = [1 if i == root else comparison[root, i] for i in range(n)]
        good_roots += all(pi*x == planted_left[root] for pi, x in zip(planted_left, columns, strict=True))
        for flip in (-1, 1):
            left = [v*flip for v in columns]
            right = {0: 1}
            cost = 0
            for square in blocks:
                for t, a, b, _, target in square[:3]:
                    right[b] = left[t]*right[a]*target
                cost += sum(rejected((left[t], right[a], right[b]), literal)
                            for t, a, b, literal, _ in square)
            best_loss = min(best_loss, cost)
    assert good_roots == 9
    assert best_loss <= 1
    print(f"55 full-affine-hull squares, 220 preferred parities, 1 corrupted comparison, "
          f"{good_roots} exact left roots, best verified native loss {best_loss}/660.")


if __name__ == "__main__":
    main()
