"""Check portfolios which retain a named part of a matching over cap-two completions."""

from itertools import combinations, permutations, product
from math import factorial

from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges


def completion_prices(n):
    orders = tuple(permutations(range(n)))
    matrices = {p: permutation_edges(p) for p in orders}
    identity = tuple(range(n))
    volumes = tuple(sum(sum(i == j for i, j in zip(identity, p)) >= k for p in orders)
                    for k in range(1, n + 1))
    assert all(count * factorial(k) <= factorial(n) for k, count in enumerate(volumes, 1))
    assert volumes[-2:] == (1, 1)

    singles = tuple(1 << j for j in range(n))
    rows = singles + tuple(a | b for a, b in combinations(singles, 2))
    inputs = requirements = 0
    for cells in product(rows, repeat=n):
        available = sum(c << (n * i) for i, c in enumerate(cells))
        contained = [p for p in orders if matrices[p] & available == matrices[p]]
        if not contained:
            continue
        inputs += 1
        for k in range(1, n + 1):
            # Each expert requests the displayed first k rows and takes the
            # lexicographically first matching satisfying that request when possible.
            chosen = {}
            for p in contained:
                chosen.setdefault(p[:k], p)
            for p in contained:
                output = chosen[p[:k]]
                assert output[:k] == p[:k] and matrices[output] & ~available == 0
                requirements += 1
    return inputs, requirements, volumes


def prime_cycles(n):
    orders = tuple(permutations(range(n)))
    shifts = [tuple((i + j) % n for i in range(n)) for j in range(n)]
    masks = {p: permutation_edges(p) for p in orders}
    count = 0
    for a, b in combinations(shifts, 2):
        union = masks[a] | masks[b]
        assert not masks[a] & masks[b]
        assert {p for p in orders if masks[p] & ~union == 0} == {a, b}
        count += 1
    return count


if __name__ == "__main__":
    for side in (2, 3, 4):
        print("Side, matchable completions, served requests, matching-agreement volumes:",
              side, *completion_prices(side))
    print("Hamiltonian shift unions at prime sides 2, 3, 5, 7:",
          [prime_cycles(side) for side in (2, 3, 5, 7)])
