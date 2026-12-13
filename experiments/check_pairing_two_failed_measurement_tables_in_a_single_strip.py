"""True support, complementary gauges, and a failed pair repaired by joining ten columns."""

from itertools import combinations, product

import networkx as nx

from check_four_edge_identities_on_punctured_prism_service_grids import configurations
from shore_syndrome_intersections_on_numbered_sat_prisms import edge_options
from unranking_four_edge_prism_matchings_before_private_edge_pins import EVEN, defect

MARKS = {
    "B": {(0, 1), (4, 9), (6, 7)},
    "L": {(0, 1), (2, 7), (4, 9)},
    "R": {(0, 1), (4, 9), (7, 8)},
}
MARK4 = ({(0, 4), (1, 5), (2, 6)}, {(0, 4), (1, 2), (2, 3)})
JOINT4 = (3, 7), (1, 5)
JOINT = (0, 5)


def states(n):
    return list(configurations(nx.ladder_graph(n), (0, n-1, 2*n-1, n)))


def side(s):
    return (s & 1) + (s >> 2 & 2), s >> 1 & 3


def parity(m, edges):
    return len(m & edges) % 2


def weighted(words, marks, y, joint, z):
    return {s: sum((-1)**(z*int(joint in m)) for t, m in words
                   if t == s and parity(m, marks) == y) for s in EVEN}


def double(n):
    cells = states(n)
    for a, x in cells:
        for b, y in cells:
            if side(a)[1] == side(b)[0]:
                yield (a & 9) | (b & 6), x, y, side(a)[1]


def convolution(left, right):
    out = dict.fromkeys(EVEN, 0)
    for a, b in product(EVEN, repeat=2):
        if side(a)[1] == side(b)[0]:
            out[(a & 9) | (b & 6)] += left[a]*right[b]
    return out


def coverage(n, compatible):
    edges = set(nx.ladder_graph(n).edges)
    for i in (1, 2):
        assert set().union(*(item[i] for item in compatible)) == edges
    assert any(pair[3] == 3 for pair in compatible)
    return 2*len(edges)+2


def initial():
    words = states(4)
    assert len(words) == 15
    for s, m in words:
        assert parity(m, MARK4[1]) == 1 ^ int((0, 4) in m) ^ int((2, 6) in m)
    pairs = list(double(4))
    assert len({(parity(a, MARK4[0]), parity(b, MARK4[1]),
                 (JOINT4[0] in a) ^ (JOINT4[1] in b)) for s, a, b, _ in pairs if not s}) == 8
    good = [item for item in pairs if all(parity(m, w) for m, w in zip(item[1:3], MARK4, strict=True))]
    assert coverage(4, good) == 22
    for z in range(2):
        left, right = (weighted(words, m, 1, e, z) for m, e in zip(MARK4, JOINT4, strict=True))
        table = convolution(left, right)
        assert defect(left) == -3 and defect(right) == -1 and not defect(table)
        assert list(table.values()) == ([12, 0, 0, 6, 2, 0, 0, 1] if not z else [0, 0, 0, 6, 0, 0, 0, -1])
        print("four-column control", z, list(table.values()))


def no_shorter_marks(words, marks):
    """Even both contact choices allowed as new predictors, modulo a constant."""
    edges = sorted(nx.ladder_graph(5).edges)
    for k in range(3):
        for chosen in combinations(range(len(edges)+4), k):
            for flip in (0, 1):
                for s, m in words:
                    bits = [int(e in m) for e in edges] + [(s >> i) & 1 for i in range(4)]
                    if parity(m, marks) != flip ^ (sum(bits[i] for i in chosen) & 1):
                        break
                else:
                    raise AssertionError(("short label", marks, chosen, flip))
    at_zero = [m for s, m in words if not s]
    assert {(parity(m, marks), int(JOINT in m)) for m in at_zero} == set(product((0, 1), repeat=2))
    for e in edges:
        assert len({parity(m, marks) ^ int(e in m) for m in at_zero}) == 2


def final():
    for phase in (0, 1):
        for w in edge_options(0, phase, phase ^ 1, (0,)*12)[1][0]:
            for a in (2, 7):
                assert (w >> a ^ w >> (a+2)) & 1
    words = states(5)
    assert len(words) == 23
    for m in MARKS.values():
        no_shorter_marks(words, m)
    for name, y, column, signed in (("B", 1, (11, 7), (1, 1)), ("L", 0, (11, 6), (-1, 2)),
                                    ("L", 1, (10, 7), (0, 1))):
        first, second = MARKS[name], MARKS["R"]
        selected = [(s, a, b, c) for s, a, b, c in double(5)
                    if parity(a, first) == y and parity(b, second)]
        assert coverage(5, [item for item in selected if not item[0]]) == 28
        for z in (0, 1):
            l = weighted(words, first, y, JOINT, z)
            r = weighted(words, second, 1, JOINT, z)
            both = convolution(l, r)
            brute = {s: sum((-1)**(z*int((JOINT in a) ^ (JOINT in b)))
                            for t, a, b, c in selected if t == s) for s in EVEN}
            assert defect(l) and defect(r) and both == brute and not defect(both)
            u, v = (column, signed)[z]
            assert [both[s] for s in (0, 6, 9, 15)] == [2*u, u, 2*v, v]
            assert [both[s] for s in (3, 5, 10, 12)] == [int(name == "L" and not y), 0, 0,
                                                         int(name == "L" and y)]
            for k in (0, 6, 9, 15):
                assert {int((JOINT in a) ^ (JOINT in b)) for t, a, b, c in selected if t == k} == {0, 1}
            print("joined", name, y, z, "defects", defect(l), defect(r), defect(both), list(both.values()))


if __name__ == "__main__":
    initial()
    final()
