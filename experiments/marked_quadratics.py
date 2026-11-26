"""Exact dimensions for two proposed spaces of quadratic consequences."""
from itertools import combinations


def rank(vectors):
    pivots = {}
    for column in vectors:
        while column:
            pivot = column.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = column
                break
            column ^= pivots[pivot]
    return len(pivots)


def values(predicate, cube):
    return sum(1 << x for x in cube if predicate(x))


def check(rows, marks, all_one_site_restrictions):
    n = len(rows)
    cube = range(1 << n)
    ones = (1 << len(cube)) - 1
    coords = [values(lambda x: x >> i & 1, cube) for i in range(n)]
    quadratic = [ones] + coords + [a & b for a, b in combinations(coords, 2)]
    linear = [values(lambda x: (m & x).bit_count() % 2, cube) for m in cube]
    partners = [linear[row ^ (marks & (1 << i))] for i, row in enumerate(rows)]
    feasible = ones
    for a, b in zip(coords, partners):
        feasible &= ones ^ (a & b)
    nullity = len(quadratic) - rank(m & feasible for m in quadratic)
    generated = []
    if all_one_site_restrictions:
        for x, z in zip(coords, partners):
            for q, p in ((x, z), (z, x)):
                local = feasible & (ones ^ q)
                for form in linear:
                    if not form & local:
                        generated.extend(((ones ^ q) & form, p & form))
    else:
        generated.extend(a & b for a, b in zip(coords, partners))
        for form in linear:
            if not form & feasible:
                generated.extend(form & a for a in [ones] + coords)
    assert all(not (v & feasible) for v in generated)
    return [x for x in cube if feasible >> x & 1], nullity, rank(generated)


if __name__ == "__main__":
    star = check([4, 4, 11, 4], 7, False)
    six = check([8, 52, 2, 49, 42, 26], 31, True)
    assert star == ([0, 5, 6, 8], 7, 6)
    assert six == ([0, 6, 9, 15, 18, 24, 32, 42], 14, 13)
    print("star", star, "six-vertex restrictions", six)
