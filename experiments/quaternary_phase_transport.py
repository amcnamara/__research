"""Verify a mod-four mixed Pfaffian obstruction inside a three-terminal pencil."""

from itertools import combinations, product

from quaternary_binary_line import plus, terminal_pair
from quaternary_descent import scaled_pair
from terminal_pfaffian_minors import bits, pfaffian


def to_ring(a, b):
    return (a % 4, b % 4)


def add(x, y):
    return to_ring(x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return to_ring(x[0] - y[0], x[1] - y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return to_ring(a * c - b * d, a * d + b * c - b * d)


ONE = (1, 0)
RING = tuple(product(range(4), repeat=2))
INVERSE = {x: y for x in RING for y in RING if mul(x, y) == ONE}


def residue(x):
    return (x[0] % 2) + 2 * (x[1] % 2)


def minor_product(x, y):
    return mul(sub(x, y), sub(INVERSE[x], INVERSE[y]))


def check_all_normalized_lifts():
    tested = residual = 0
    for x, y in product(INVERSE, repeat=2):
        if (residue(x), residue(y)) != (2, 3):
            continue
        tested += 1
        if minor_product(ONE, x) == minor_product(ONE, y) == ONE:
            residual += 1
            assert add(x, y) == ONE and mul(x, y) == ONE
            assert minor_product(x, y) == (3, 0)
    assert (tested, residual) == (16, 1)
    return tested, residual


def instance(edge, swapped):
    n = 6
    graph = [[0] * n for _ in range(n)]
    for i, j in [(0, 2), (0, 3), (0, 4), (1, 2), (1, 4)]:
        graph[i][j] = graph[j][i] = 1
    graph[1][5] = graph[5][1] = int(edge)
    labels = [0, 2, 0, 4, 4, 3]
    if swapped:
        labels = [(v & 1) | ((v & 2) << 1) | ((v & 4) >> 1) for v in labels]
    return graph, labels


def test_instances():
    total = 0
    for edge, swapped in product([False, True], repeat=2):
        graph, labels = instance(edge, swapped)
        base, delta = terminal_pair(graph, labels)
        assert [[base[i][j] for j in (2, 3, 4)] for i in (0, 1)] == [[1, 1, 1], [1, 2, 3]]
        assert not any(base[i][j] for shore in [(0, 1), (2, 3, 4)]
                       for i, j in combinations(shore, 2))
        assert scaled_pair([base]) is None
        direct = []
        for mask in range(1 << len(labels)):
            vertices = list(bits(mask))
            if any(sum(graph[i][j] for j in vertices) % 2 for i in vertices):
                continue
            label = 0
            for i in vertices:
                label ^= labels[i]
            if label == 1:
                direct.append(mask)
        den, num = pfaffian(base), pfaffian(plus(base, delta))
        found = any(num(mask) and not den(mask) for mask in range(1 << len(base)))
        assert bool(direct) == found == (not edge)
        total += 1
    return total


def verify_chart_pair():
    # The coefficients encode a+b*omega before reduction by (1-omega) or (2).
    units = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
    residues = lambda z: ((z[0] + z[1]) % 3, residue(z))
    lifted = {residues(z): z for z in units}
    assert len(lifted) == 6
    matching_terms = [(1, 0), (1, 0), (0, -1)]
    full = tuple(map(sum, zip(*matching_terms)))
    a, b = full
    assert a * a - a * b + b * b == 7
    assert lifted[residues(full)] == (0, 1)
    assert full != lifted[residues(full)]


if __name__ == '__main__':
    print('normalized slope pairs, pairs satisfying two minor tests:', check_all_normalized_lifts())
    print('three-terminal instance/chart combinations:', test_instances())
    verify_chart_pair()
    print('paired-chart Pfaffian has norm seven')
