"""Exhaust binary planes on four dimensions and test a five-line quaternary obstruction."""

from collections import Counter
from itertools import combinations

from check_all_linear_actions_on_the_received_prism_planes import all_maps, prism, rank, statistics
from local_linear_actions_on_binary_plane_configurations import (
    MissingAction, Projector, action_equations, certify, dependencies, sum_selected,
)


def check(planes, expected):
    result = certify(planes)
    ordered = tuple(sorted(planes))
    if not expected:
        assert isinstance(result, MissingAction)
        assert set(result.defining_rows) <= set(action_equations(ordered))
        assert sum_selected(result.defining_rows, (1 << len(result.defining_rows))-1) == (
            result.local_parity << (4*result.plane))
        return
    assert isinstance(result, Projector)
    left, right = zip(*result.images, strict=True)
    assert rank((*left,*right)) == rank(left)+rank(right)
    assert tuple(dependencies(left)) == tuple(dependencies(right))
    assert all({a,b,a^b} == set(plane) for (a,b),plane in zip(result.images,ordered,strict=True))


def small_planes():
    planes = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,16),2)})
    counts = Counter()
    def subsets(prefix, remaining):
        for i,p in enumerate(remaining):
            family = (*prefix,p)
            check(family, len(family) <= 3)
            counts[len(family)] += 1
            subsets(family, [q for q in remaining[i+1:] if set(p).isdisjoint(q)])
    subsets((),planes)
    intersect = 0
    for a,b in combinations(planes,2):
        if not set(a).isdisjoint(b):
            check((a,b),False)
            intersect += 1
    return counts,intersect


def five_points():
    # Coefficient labels use the polynomial basis 1,omega with omega^2=omega+1.
    def rotate(x):
        return (0,2,3,1)[x]
    def packed(column):
        return sum(v << (2*i) for i,v in enumerate(column))
    columns = [(1,t,(0,1,3,2)[t]) for t in range(4)]+[(0,0,1)]
    planes = []
    for col in columns:
        a, b = packed(col), packed(tuple(map(rotate,col)))
        planes.append(tuple(sorted((a,b,a^b))))
    assert all(rank(v for p in subset for v in p) == 6 for subset in combinations(planes,3))
    check(planes, False)
    assert statistics(all_maps(planes)[0]) == (4,3,2,2)
    for omit in range(5):
        check(planes[:omit] + planes[omit+1:], True)
    return planes


if __name__ == "__main__":
    counts, intersect = small_planes()
    assert counts == {1:35, 2:280, 3:560, 4:280, 5:56} and intersect == 315
    print("four-dimensional skew families", dict(counts), "intersecting pairs", intersect)
    five = five_points()
    good = ((1,2,3),(4,8,12),(5,10,15))
    check((*good, *(tuple(v << 4 for v in p) for p in five)), False)
    _, _, _, _, planes = prism()
    check(planes, True)
    print("five-point U(3,5) rejects, all five single deletions pass; prism certifies")
