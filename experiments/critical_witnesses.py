"""Check even-cut forest certificates and arbitrary two-bit demands in small Laman cores."""

from functools import reduce
from itertools import combinations, product
from operator import xor
from random import Random


def is_forest(edges):
    parent = {}

    def root(v):
        while v in parent:
            v = parent[v]
        return v

    for u, v in edges:
        a, b = root(u), root(v)
        if a == b:
            return False
        parent[a] = b
    return True


def smallest_tight_subset(n, edges):
    masks = [(1 << u) | (1 << v) for u, v in edges]
    candidates = sorted((s for s in range(1 << n) if s.bit_count() >= 3),
                        key=int.bit_count)
    smallest = None
    for s in candidates:
        count = sum(e & s == e for e in masks)
        bound = 2*s.bit_count() - 3
        if count > bound:
            return None
        if count == bound and smallest is None:
            smallest = s
    return smallest


def pack_cut(n, edges, shore):
    """Independently enumerate candidate spanning trees after the cut has been forced."""
    outside = [e for e in edges if not shore.intersection(e)]
    cut = [e for e in edges if len(shore.intersection(e)) == 1]
    inside = [e for e in edges if len(shore.intersection(e)) == 2]
    for extra in combinations(outside, n-1-len(cut)):
        tree = cut + list(extra)
        other = inside + [e for e in outside if e not in extra]
        if is_forest(tree) and is_forest(other):
            assert len(tree) == n-1 and len(other) == n-2
            return tree, other
    raise AssertionError((n, edges, shore))


def solve_forest(edges, demands):
    """Solve binary boundary equations one leaf at a time."""
    remaining = set(edges)
    solution = {}
    while remaining:
        vertices = [v for e in remaining for v in e]
        leaf = next(v for v in vertices if vertices.count(v) == 1)
        edge = next(e for e in remaining if leaf in e)
        neighbor = next(v for v in edge if v != leaf)
        solution[edge] = demands[leaf]
        demands[neighbor] ^= demands[leaf]
        demands[leaf] = 0
        remaining.remove(edge)
    assert not any(demands)
    return solution


def evaluate(function, x):
    return (function & x).bit_count() % 2


def check_boundary(n, edges, shore, packing, demand):
    tree, two_forest = packing
    total = reduce(xor, (demand[v] for v in shore), 0)
    first = next(k for k in (1, 2, 3) if evaluate(k, total) == 0)
    second = next(k for k in (1, 2, 3) if k != first)
    words = []
    for linear, ones, unknown in ((first, tree, two_forest), (second, two_forest, tree)):
        residual = [evaluate(linear, value) for value in demand]
        values = {}
        for edge in ones:
            values[edge] = 1
            for v in edge:
                residual[v] ^= 1
        values.update(solve_forest(unknown, residual))
        words.append(values)
    actual = [0]*n
    for edge in edges:
        label = words[0][edge] + 2*words[1][edge]
        assert label != 0
        for v in edge:
            actual[v] ^= label
    expected = [evaluate(first, x) + 2*evaluate(second, x) for x in demand]
    assert actual == expected


def check_core(n, edges, rng, exhaustive):
    degrees = [sum(v in e for e in edges) for v in range(n)]
    shores = [(v,) for v in range(n) if not degrees[v] % 2] or list(edges)
    comparisons = 0
    for vertices in shores:
        shore = set(vertices)
        packing = pack_cut(n, edges, shore)
        if exhaustive:
            prefixes = product(range(4), repeat=n-1)
        else:
            prefixes = ([rng.randrange(4) for _ in range(n-1)] for _ in range(4))
        for prefix in prefixes:
            demand = list(prefix) + [reduce(xor, prefix, 0)]
            check_boundary(n, edges, shore, packing, demand)
            comparisons += 1
    return len(shores), comparisons


def main():
    rng = Random(1621)
    small = cuts = comparisons = 0
    for n in range(3, 7):
        for edges in combinations(combinations(range(n), 2), 2*n-3):
            core = smallest_tight_subset(n, edges)
            if core is None:
                continue
            small += 1
            if core == (1 << n)-1:
                new_cuts, new_comparisons = check_core(n, edges, rng, exhaustive=True)
                cuts += new_cuts
                comparisons += new_comparisons

    for n in (10, 12):
        found = 0
        for _ in range(200000):
            stubs = [v for v in range(n) for _ in range(5 if v < (n-6)//2 else 3)]
            rng.shuffle(stubs)
            edges = tuple(sorted(tuple(sorted(e)) for e in zip(stubs[::2], stubs[1::2])))
            if any(u == v for u, v in edges) or len(set(edges)) != len(edges):
                continue
            if smallest_tight_subset(n, edges) != (1 << n)-1:
                continue
            new_cuts, new_comparisons = check_core(n, edges, rng, exhaustive=False)
            cuts += new_cuts
            comparisons += new_comparisons
            found += 1
            if found == 2:
                break
        assert found == 2
    print(f'{small} labelled Laman graphs through six vertices, four larger all-odd cores')
    print(f'{cuts} forest certificates and {comparisons} balanced boundary tests passed')


if __name__ == '__main__':
    main()
