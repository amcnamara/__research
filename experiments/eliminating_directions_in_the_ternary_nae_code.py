"""Exact ternary fiber tests and blind decoding of the signed five-row torus."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def fiber_controls():
    count = 0
    for s in range(9):
        for offsets in product(range(3), repeat=s):
            lifts = [t for t in range(3) if all((t + b) % 3 for b in offsets)]
            triple_test = all((a + b + c) % 3 or a == b for a, b, c in combinations(offsets, 3))
            assert bool(lifts) == triple_test
            assert len(lifts) == 3 - len(set(offsets))
            count += 1
    for a, b, c, d in product((1, -1), repeat=4):
        z = a + b + c + d
        assert all((z - f) % 3 for f in (a, b, c, d)) == (z % 3 == 0)
        helpers = [p for p in (1, -1) if (a + b + p) % 3 and (a + c - p) % 3]
        assert bool(helpers) == (b != c or a == -b) == bool((a + b + c) % 3)
    # The three forms before elimination can leave a genuine implication on a
    # quotient of rank two. Its seven good points are neither an equation nor
    # a single homogeneous nonzero form on that unconstrained quotient.
    accepted = [(u, d) for u, d in product(range(3), repeat=2) if u or not d]
    assert len(accepted) == 7
    local_rows = [(1, 2, 4), (1, 3, 4), (2, 3, 4), (1, 2, 5), (1, 3, -5)]
    forms = [(i,) for i in range(1, 6)] + local_rows
    for triple in combinations(forms, 3):
        for t, u in product((1, -1), repeat=2):
            total = [0] * 5
            for row, sign in zip(triple, (1, t, u)):
                for lit in row:
                    total[abs(lit) - 1] += sign * (1 if lit > 0 else -1)
            assert any(v % 3 for v in total)
    weights = [sum(v != 0 for v in word) + sum((sum(word) - v) % 3 != 0 for v in word)
               for word in product(range(3), repeat=4) if any(word)]
    assert min(weights) == 4
    print(f"{count} exact three-value fibers through support eight; all signed cell charts passed.")


def scope(row):
    return tuple(sorted(map(abs, row)))


def canon(row):
    row = sorted(row, key=abs)
    return tuple(lit if row[0] > 0 else -lit for lit in row)


def tetra_pins(rows):
    by_pair = defaultdict(set)
    faces = set(map(canon, rows))
    for row in faces:
        for pair in combinations(scope(row), 2):
            by_pair[pair].add(scope(row))
    candidates = {tuple(sorted(set(a) | set(b))) for group in by_pair.values()
                  for a, b in combinations(group, 2)}
    pins = []
    for sites in sorted(candidates):
        for signs in product((1, -1), repeat=3):
            cell = (sites[0], *(v * s for v, s in zip(sites[1:], signs)))
            if all(canon(face) in faces for face in combinations(cell, 3)):
                pins.append(cell)
    return pins


def relay_elimination(rows):
    incidence = defaultdict(list)
    for idx, row in enumerate(rows):
        for site in scope(row):
            incidence[site].append(idx)
    removed, relays, recovered = set(), [], []
    for site, indices in incidence.items():
        if len(indices) != 2:
            continue
        i, j = indices
        a = {abs(x): x for x in rows[i]}
        b = {abs(x): x for x in rows[j]}
        shared = (a.keys() & b.keys()) - {site}
        if len(shared) != 1:
            continue
        common, = shared
        flip = 1 if a[common] == b[common] else -1
        if a[site] != -flip * b[site] or i in removed or j in removed:
            continue
        first, = a.keys() - b.keys()
        second, = b.keys() - a.keys()
        recovered.append(canon((a[common], a[first], flip * b[second])))
        removed.update((i, j))
        relays.append((site, rows[i], rows[j]))
    return [row for i, row in enumerate(rows) if i not in removed] + recovered, relays


def add3(x, y):
    """Coordinatewise addition of packed ternary row vectors."""
    a, b = x
    c, d = y
    empty_x, empty_y = ~(a | b), ~(c | d)
    return ((a & empty_y) | (c & empty_x) | (b & d),
            (b & empty_y) | (d & empty_x) | (a & c))


def kernel_line(sites, pins):
    coordinate = {v: 1 << i for i, v in enumerate(sites)}
    pivots = {}
    for pin in pins:
        row = (sum(coordinate[v] for v in pin if v > 0),
               sum(coordinate[-v] for v in pin if v < 0))
        while row != (0, 0):
            used = row[0] | row[1]
            pivot = used & -used
            if pivot not in pivots:
                pivots[pivot] = row if pivot & row[0] else row[::-1]
                break
            base = pivots[pivot]
            row = add3(row, base[::-1] if pivot & row[0] else base)
    free, = set(coordinate.values()) - pivots.keys()
    plus, minus = free, 0
    for pivot in sorted(pivots, reverse=True):
        a, b = pivots[pivot]
        dot = ((a & plus).bit_count() + (b & minus).bit_count()
               - (a & minus).bit_count() - (b & plus).bit_count()) % 3
        if dot == 1:
            minus |= pivot
        elif dot == 2:
            plus |= pivot
    assert (plus | minus).bit_count() == len(sites)
    solution = {v: 1 if coordinate[v] & plus else -1 for v in sites}
    assert all(sum(solution[abs(lit)] * (1 if lit > 0 else -1) for lit in pin) % 3 == 0
               for pin in pins)
    return solution, len(pivots)


def passes(row, word):
    return bool(sum(word[abs(lit)] * (1 if lit > 0 else -1) for lit in row) % 3)


def check_torus(length=27):
    n = length**2
    rng = Random(730012)
    names = list(range(1, 3 * n + 1))
    rng.shuffle(names)
    hidden = {v: rng.choice((1, -1)) for v in names[:n]}
    rows = []

    def position(i, j):
        return names[(i % length) * length + (j % length)]

    helper = iter(names[n:])
    for i, j in product(range(length), repeat=2):
        for di, dj in ((1, 0), (0, 1)):
            indices = [position(i + s * di, j + s * dj) for s in (0, 1, 7, 3)]
            a, b, c, d = [side * hidden[v] * v for side, v in zip((1, -1, -1, 1), indices)]
            p = next(helper) * rng.choice((-1, 1))
            for row in ((a, b, d), (a, c, d), (b, c, d), (a, b, p), (a, c, -p)):
                flip = rng.choice((1, -1))
                rows.append(tuple(flip * value for value in rng.sample(row, 3)))
    rng.shuffle(rows)
    assert len(set(map(scope, rows))) == len(rows) == 10 * n
    degree = Counter(site for row in rows for site in scope(row))
    assert Counter(degree.values()) == {26: n, 2: 2 * n}
    assert not tetra_pins(rows)
    projected, relays = relay_elimination(rows)
    assert len(projected) == 8 * n and len(relays) == 2 * n
    pins = tetra_pins(projected)
    assert len(pins) == 2 * n
    base_sites = sorted({v for row in projected for v in scope(row)})
    solution, rank = kernel_line(base_sites, pins)
    assert all(solution[v] == hidden[v] for v in base_sites) or all(
        solution[v] == -hidden[v] for v in base_sites)
    for orientation in (1, -1):
        word = {v: orientation * value for v, value in solution.items()}
        for p, first, second in relays:
            for value in (1, -1):
                word[p] = value
                assert passes(first, word) and passes(second, word)
            word[p] = rng.choice((1, -1))
        assert all(passes(row, word) for row in rows)
    print(f"{length} by {length} torus: {len(rows)} distinct shuffled signed clauses,"
          f" {len(pins)} restored four-form pins, ternary rank {rank},"
          f" exactly 2^{len(relays) + 1} perfect words.")


if __name__ == "__main__":
    fiber_controls()
    check_torus()
