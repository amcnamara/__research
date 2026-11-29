"""Finite orbits, arbitrary one-site paths, commuting returns and based witnesses."""

from array import array
from collections import Counter
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import product
from random import Random

import numpy as np

from congruence_classes_on_the_cold_selector_torus import origin_class
from noncommuting_returns_on_the_selector_torus import (
    cyclic_components, decreasing_parents, multiply, pack_pairs_or_delete,
)
from shear_returns_on_the_cold_selector_torus import IDENTITY, PORTS, consistently_lifts, inverse, linear_step
from visible_residue_selector_patterns import CROSS, cut_saving, label, move, neighbors


def energies(vertices, side):
    positions = {v: i for i, v in enumerate(vertices)}
    fields = []
    links = []
    for v in vertices:
        near = neighbors(v, side)
        fields.append(sum(1 if label(CROSS, v) == label(CROSS, w) else -1 for w in near)
                      - near.count(v))
        counts = Counter(positions[w] for w in near if w in positions and w != v)
        assert all(label(CROSS, v) == label(CROSS, vertices[i]) for i in counts)
        links.append([sum(1 << i for i, value in counts.items() if value >= j)
                      for j in range(1, max(counts.values(), default=0)+1)])
    result = array("i", [0])*(1 << len(vertices))
    for mask in range(1, len(result)):
        bit = mask & -mask
        i = bit.bit_length()-1
        smaller = mask ^ bit
        result[mask] = result[smaller] + fields[i] - 2*sum((smaller & hits).bit_count()
                                                           for hits in links[i])
    return result


def communication_height(energy, target):
    size = len(energy).bit_length()-1
    floor = array("i", [1000000])*len(energy)
    parent = {0: None}
    floor[0] = 0
    pending = [(0, 0)]
    while pending:
        value, word = heappop(pending)
        if value != floor[word]:
            continue
        if word == target:
            path = []
            while word is not None:
                path.append(word)
                word = parent[word]
            assert all((a^b).bit_count() == 1 for a, b in zip(path, path[1:]))
            assert max(energy[w] for w in path) == value
            return value, len(path)-1
        for i in range(size):
            child = word ^ (1 << i)
            bound = max(value, energy[child])
            if bound < floor[child]:
                floor[child] = bound
                parent[child] = word
                heappush(pending, (bound, child))
    raise AssertionError("the Boolean cube is connected")


def finite_barriers():
    core = sorted(origin_class(36, 12))
    rhs = []
    rng = Random(190)
    direct = 0
    for extra in ([], [(r+1, c) for r, c in core]):
        vertices = core+extra
        energy = energies(vertices, 36)
        cases = range(len(energy)) if not extra else [rng.randrange(len(energy)) for _ in range(4096)]
        for mask in cases:
            changed = {v for i, v in enumerate(vertices) if mask >> i & 1}
            assert energy[mask] == -cut_saving(CROSS, changed, 36)
            direct += 1
        target = (1 << len(core))-1
        assert energy[target] == energy[0] == 0
        height, steps = communication_height(energy, target)
        assert height > 0
        rhs.append((len(vertices), len(energy), height, steps))
    return rhs, direct


def orbit_gaps():
    bound = []
    for prime in (3, 5, 7, 11):
        sites = [v for v in product(range(prime), repeat=2) if v != (0, 0)]
        n = len(sites)
        ids = {v: i for i, v in enumerate(sites)}
        matrix = 4*np.eye(n, dtype=object)
        for i, v in enumerate(sites):
            for axis, sign in product(range(2), (-1, 1)):
                matrix[i, ids[move(v, axis, 0, sign, prime)]] += 1
        assert np.array_equal(matrix.T, matrix) and set(matrix.sum(axis=1)) == {8}
        t = 1
        while 2*n*matrix.min() < 8**t:
            matrix = matrix @ matrix
            t *= 2
            assert t <= 256
        bound.append((prime, n, t))
    return bound


def labels(walk, side):
    value = IDENTITY
    assert walk and walk[0][0] == walk[-1][1]
    for now, following in zip(walk, walk[1:]+walk[:1]):
        u, v, axis, off, sign = now
        assert move(u, axis, off, sign, side) == v == following[0]
        value = linear_step(value, axis, sign)
    return value


def holonomies():
    cases = pairs_seen = checked = 0
    rng = Random(94)
    for side in (9, 12, 15, 18, 21, 24, 36):
        for c in range(side):
            line = {(r, c) for r in range(side)}
            assert cyclic_components(line, side) and not consistently_lifts(line, side)
            cases += 1
        for k in range(8):
            group = origin_class(side, 3)
            selected = group if k == 0 else {v for v in group if rng.random() < (1-k/16)}
            packed, removed = pack_pairs_or_delete(selected, side, F(1, 4))
            used = set()
            for a, b in packed:
                assert a[0][0] == b[0][0]
                x, y = labels(a, side), labels(b, side)
                assert multiply(x, y) != multiply(y, x)
                assert all(multiply(z, zinv) == IDENTITY for z, zinv in
                           ((x, labels([inverse(e) for e in reversed(a)], side)),
                            (y, labels([inverse(e) for e in reversed(b)], side))))
                rows = ((x[0]-1, x[1]), (x[2], x[3]-1), (y[0]-1, y[1]), (y[2], y[3]-1))
                assert any(u*v1 != u1*v for u, u1 in rows for v, v1 in rows)
                support = {e[0] for e in a+b}
                assert not support.intersection(used)
                used.update(support)
                pairs_seen += 1
            assert cyclic_components(selected - removed - used, side)
            assert 4*len(removed) <= len(selected)
            if k == 0:
                assert packed
            checked += 1
    return cases, checked, pairs_seen


def simultaneous_roots():
    """Count affine fixed roots directly, including inconsistent congruences on composite sides."""
    forms = set()
    for length in (1, 2):
        for word in product(PORTS, repeat=length):
            images = [(0, 0), (1, 0), (0, 1)]
            for port in word:
                images = [move(v, *port) for v in images]
            (r, c), (u, v), (w, z) = images
            forms.add(((u-r, w-r, v-c, z-c), (r, c)))
    pairs = multiple = empty = 0
    for side in (6, 9, 12, 15, 24):
        fixed = []
        for matrix, (r, c) in sorted(forms):
            a, b, d, e = matrix
            roots = {(x, y) for x, y in product(range(side), repeat=2)
                     if ((a-1)*x+b*y+r) % side == 0 and (d*x+(e-1)*y+c) % side == 0}
            fixed.append((matrix, roots))
        for i, (first, left) in enumerate(fixed):
            for second, right in fixed[:i]:
                if multiply(first, second) == multiply(second, first):
                    continue
                a, b, c, d = first
                e, f, g, h = second
                rows = ((a-1, b), (c, d-1), (e-1, f), (g, h-1))
                minors = {abs(x*t-y*z) for x, y in rows for z, t in rows} - {0}
                count = len(left & right)
                assert minors and count <= min(minors)
                pairs += 1
                multiple += count > 1
                empty += count == 0
    assert multiple and empty
    return pairs, multiple, empty


def integer_orbit():
    center = {(0, 0), (0, 1), (1, 0)}
    checked = 0
    for v in product(range(-64, 65), repeat=2):
        parents = decreasing_parents(v)
        assert len(parents) == 2
        if v != (0, 0):
            assert any(w != v for w in parents)
        checked += 1
    candidates = {v for u in center for v in neighbors(u)}-center
    assert not any(label(27, v) and set(decreasing_parents(v))-{v} <= center for v in candidates)
    flats = []
    for select in product(range(2), repeat=3):
        word = {v for v, b in zip(sorted(center), select) if b}
        if cut_saving(27, word) == 0:
            flats.append(sorted(word))
    assert len(flats) == 5
    return checked, len(flats)


if __name__ == "__main__":
    print("exact threshold paths, all available states and independent cuts", *finite_barriers(), flush=True)
    print("certified powers on the prime four-port orbits", orbit_gaps(), flush=True)
    print("commuting lines, packed subsets and noncommuting certificates", *holonomies(), flush=True)
    print("affine pairs on composite sides, multiple roots and empty intersections",
          *simultaneous_roots(), flush=True)
    print("integral root degrees and all finite flat changes", *integer_orbit(), flush=True)
