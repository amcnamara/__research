"""Exhaustive checks of the one-readout cofactor and exceptional-mark tests."""

from collections import deque
from itertools import combinations
from time import perf_counter


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def parity(word):
    return word.bit_count() % 2


def determinant(rows, columns):
    vectors = [row & columns for row in rows]
    for i, j in enumerate(bits(columns)):
        pivot = next((k for k in range(i, len(rows)) if vectors[k] >> j & 1), None)
        if pivot is None:
            return 0
        vectors[i], vectors[pivot] = vectors[pivot], vectors[i]
        for k in range(i + 1, len(rows)):
            if vectors[k] >> j & 1:
                vectors[k] ^= vectors[i]
    return 1


def principal_data(matrix):
    """Return determinants and rows of the padded adjugate for each selector."""
    data = []
    for sites in range(1 << len(matrix)):
        indices = list(bits(sites))
        rows = [matrix[j] for j in indices]
        det = determinant(rows, sites)
        adjugate = [0] * len(matrix)
        for i in indices:
            for j in indices:
                adjugate[i] |= determinant(
                    [matrix[k] for k in indices if k != j], sites ^ (1 << i)
                ) << j
        data.append((det, adjugate))
    return data


def paths_from_probe(matrix, probe):
    order = list(bits(probe))
    paths = {i: 1 << i for i in order}
    queue = deque(order)
    while queue:
        i = queue.popleft()
        for j in bits(matrix[i]):
            if j in paths:
                continue
            paths[j] = paths[i] | (1 << j)
            order.append(j)
            queue.append(j)
    return [(j, paths[j]) for j in order]


def row_product(probe, rows):
    answer = 0
    for i in bits(probe):
        answer ^= rows[i]
    return answer


def universal_configuration(matrix):
    n = len(matrix)
    reciprocal = 0
    for i, row in enumerate(matrix):
        if any(matrix[j] >> i & 1 for j in bits(row)):
            reciprocal |= 1 << i
    for i, row in enumerate(matrix):
        if any(not (matrix[j] >> i & 1) for j in bits(row & reciprocal)):
            return True
    oriented = ((1 << n) - 1) ^ reciprocal
    # Every remaining vertex in a stable, nonempty subset has a successor there.
    active = oriented
    while active:
        smaller = sum(1 << i for i in bits(active) if matrix[i] & active)
        if smaller == active:
            return True
        active = smaller
    return False


def verify(matrix, counters):
    n = len(matrix)
    universe = 1 << n
    data = principal_data(matrix)
    products = [sum(parity(row & y) << i for i, row in enumerate(matrix)) for y in range(universe)]
    feasible_at_mark = [
        [y for y in range(universe) if (products[y] ^ mark) & y == 0]
        for mark in range(universe)
    ]
    universal_probes = []
    for probe in range(1, universe):
        conditions = [(det, row_product(probe, adjugate)) for det, adjugate in data]
        paths = paths_from_probe(matrix, probe)
        known = candidate = 0
        for j, sites in paths:
            det, row = conditions[sites]
            assert row & ~known == 1 << j
            candidate |= (1 ^ det ^ parity(row & candidate)) << j
            known |= 1 << j
        bad = []
        for mark, witnesses in enumerate(feasible_at_mark):
            positive = any(parity(y & probe) for y in witnesses)
            predicted = any(row and parity(row & mark) == det for det, row in conditions)
            assert positive == predicted
            if not positive:
                bad.append(mark)
            if (candidate ^ mark) & known:
                sites = next(t for _, t in paths if parity(conditions[t][1] & mark) == conditions[t][0])
                # Solve the selected equations by independent exhaustive search here.
                assert any(
                    y & ~sites == 0 and (products[y] ^ mark) & sites == 0 and parity(y & probe)
                    for y in witnesses
                )
        if bad:
            assert bad == [v for v in range(universe) if (v ^ candidate) & known == 0]
        else:
            universal_probes.append(probe)
        counters[0] += 1
        counters[1] += bool(bad)
        counters[2] += len(bad)
    assert bool(universal_probes) == universal_configuration(matrix)
    if universal_probes:
        assert len(universal_probes) * 8 >= universe
        assert min(probe.bit_count() for probe in universal_probes) <= 3


def main():
    start = perf_counter()
    for n in range(1, 5):
        counters = [0, 0, 0]
        arcs = [(a, b) for a, b in combinations(range(n), 2)] + [
            (b, a) for a, b in combinations(range(n), 2)
        ]
        for mask in range(1 << len(arcs)):
            matrix = [0] * n
            for k in bits(mask):
                a, b = arcs[k]
                matrix[a] |= 1 << b
            verify(matrix, counters)
        print(f"n={n} graph-probes={counters[0]} with-exception={counters[1]} rejecting-marks={counters[2]}")
    print(f"Elapsed {perf_counter() - start:.2f}s")


if __name__ == "__main__":
    main()
