"""Exact controls for quotient guard queries, density contractions and kernel omissions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from three_hole_augmentations import two_sat


def parity(word, row):
    return (word & row).bit_count() % 2


def span(rows):
    result = {0}
    for row in rows:
        if row not in result:
            result.update([x ^ row for x in result])
    return result


def all_subspaces(dimension):
    spaces = {frozenset({0})}
    for row in range(1, 1 << dimension):
        spaces.update([frozenset(space | {v ^ row for v in space}) for space in spaces])
    return spaces


def guard_controls():
    n = 3
    forms = [(0, 1), (1, 0), (1, 1), (2, 0), (3, 1), (4, 0), (5, 1), (6, 0), (7, 1)]
    rng = Random(2301)
    blocks = []
    for i in range(len(forms)):
        for _ in range(2):
            j, k = rng.sample([1, 2, 3], 2)
            blocks.append((i, rng.randrange(2), rng.choice((-j, j)), rng.choice((-k, k))))
    # The same physical class with both offsets also controls inconsistent active pairs.
    blocks.extend([(1, 0, 1, 2), (2, 1, 1, -2)])
    all_rows = 0
    oracle_counts = Counter()
    restoration = 0
    nonliftable = 0
    for fixed in ((), (3,), (4,), (1, 6)):
        kernel_rows = span(fixed)
        reduced = [min(x ^ v for v in kernel_rows) for x, _ in forms]
        classes = sorted(set(reduced) - {0})
        for rhs in product((0, 1), repeat=len(fixed)):
            points = [x for x in range(1 << n) if tuple(parity(x, p) for p in fixed) == rhs]
            anchor = points[0]
            offsets = [parity(anchor, g) ^ c for g, c in forms]
            images = {tuple(parity(x ^ anchor, g) for g in classes) for x in points}
            for x in points:
                for (row, c), g, offset in zip(forms, reduced, offsets):
                    assert (parity(row, x) ^ c) == (parity(x ^ anchor, g) ^ offset)
                    all_rows += 1
            for values in product((None, 0, 1), repeat=len(classes)):
                assignment = dict(zip(classes, values))
                assignment[0] = 0
                actual = [(None if assignment[g] is None else offset ^ assignment[g])
                          for g, offset in zip(reduced, offsets)]
                retained = [b for b in blocks if actual[b[0]] is not None]
                queries = []
                for i, t, j, k in retained:
                    queries.extend([(-j, k), (j, -k)] if actual[i] == t else [(-j, -k)])
                model = two_sat(3, queries)

                def failed(i, t, j, k, right, left):
                    def truth(lit):
                        return ((right >> (abs(lit)-1)) & 1) == (lit > 0)
                    return (left == t) + truth(j) + truth(k) == 2

                passing = [right for right in range(8) if all(
                    not failed(i, t, j, k, right, actual[i]) for i, t, j, k in retained)]
                assert (model is not None) == bool(passing)
                if model is not None:
                    assert sum(1 << (j-1) for j in model) in passing
                oracle_counts[bool(passing)] += 1
                if not any(all(b is None or b == a for a, b in zip(image, values)) for image in images):
                    nonliftable += 1
                omitted = [g for g in classes if assignment[g] is None]
                for right in range(8):
                    best = 0
                    restored = actual.copy()
                    for g in omitted:
                        group = [b for b in blocks if reduced[b[0]] == g]
                        losses = [sum(failed(*b, right, offsets[b[0]] ^ bit) for b in group)
                                  for bit in (0, 1)]
                        bit = int(losses[1] < losses[0])
                        assert 2*losses[bit] <= sum(losses) <= len(group)
                        best += losses[bit]
                        for i, r in enumerate(reduced):
                            if r == g:
                                restored[i] = offsets[i] ^ bit
                    assert sum(failed(*b, right, restored[b[0]]) for b in blocks) == (
                        best + sum(failed(*b, right, actual[b[0]]) for b in retained))
                    assert all(new == old for new, old in zip(restored, actual) if old is not None)
                    restoration += 1
    assert min(oracle_counts.values()) > 0 and nonliftable > 0
    return all_rows, oracle_counts[True], oracle_counts[False], restoration, nonliftable


def subset_data(weights):
    items = tuple(weights)
    data = []
    for size in range(len(items)+1):
        for subset in combinations(items, size):
            space = span(subset)
            data.append((set(subset), space, len(space).bit_length()-1,
                         sum(weights[i] for i in subset)))
    return data


def density_controls():
    rng = Random(2302)
    configurations = [{v: 1 for v in range(1, 8)},
                      {**{v: 1 for v in range(1, 8)}, 8: 1, 9: 1, 12: 1},
                      {1: 2, 2: 1, 4: 1, 8: 2},
                      {1: 4, 2: 1, 3: 1, 4: 3, 8: 1}]
    for _ in range(25):
        configurations.append({i: rng.randrange(1, 5) for i in rng.sample(range(1, 16), 8)})
    balances = minimizers = 0
    for trial, weights in enumerate(configurations):
        lam = 2 if trial < 4 else rng.randrange(2, 5)
        data = subset_data(weights)
        best = min(lam*rank - cost for _, _, rank, cost in data)
        if trial == 0:
            violations = [a for a, _, rank, cost in data if cost > lam*rank]
            assert violations == [set(range(1, 8))]
        for subset, frozen, rank, charge in data:
            if lam*rank-charge != best:
                continue
            minimizers += 1
            assert set(weights) & frozen == subset
            assert lam*rank <= charge
            quot = Counter()
            for row in set(weights)-subset:
                quot[min(row ^ a for a in frozen)] += weights[row]
            assert 0 not in quot
            for _, _, r, w in subset_data(quot):
                assert w <= lam*r
                balances += 1
    return minimizers, balances


def omission_controls():
    dimension = 4
    balanced = [{v: 1 for v in (1, 2, 3, 4, 5, 6, 8, 9)},
                {1: 2, 2: 2, 4: 1, 8: 1}, {2: 1, 4: 1, 8: 1, 6: 1, 10: 1, 12: 1}]
    spaces = all_subspaces(dimension)
    cases = inequalities = 0
    for weights in balanced:
        assert all(w <= 2*r for _, _, r, w in subset_data(weights))
        total = sum(weights.values())
        for b in (1, 2):
            maps = list(product(range(1 << dimension), repeat=b))
            kernels = [frozenset(x for x in range(1 << dimension)
                                 if all(parity(x, row) == 0 for row in mapping)) for mapping in maps]
            costs = [sum(w for row, w in weights.items() if row in kernel) for kernel in kernels]
            for required in spaces:
                rank = len(required).bit_length()-1
                if rank > 2:
                    continue
                conditioned = [i for i, kernel in enumerate(kernels) if required <= kernel]
                assert len(conditioned) * 2**(b*rank) == len(maps)
                inside = sum(w for row, w in weights.items() if row in required)
                budget = inside + Fraction(total-inside, 2**b)
                assert Fraction(sum(costs[i] for i in conditioned), len(conditioned)) == budget
                assert inside <= 2*rank
                assert min(costs[i] for i in conditioned) <= budget
                if rank and inside >= 2:
                    inequalities += 1
                cases += 1
    return cases, inequalities


if __name__ == "__main__":
    print("Affine evaluations, feasible/infeasible queries, raw restorations, empty pullbacks:",
          *guard_controls())
    print("Density minimizers and quotient inequalities:", *density_controls())
    print("Whole-subspace kernel omissions, with multiple units of protected mass:", *omission_controls())
