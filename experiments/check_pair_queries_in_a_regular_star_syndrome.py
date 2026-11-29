"""Exact query witnesses, tree-exposure budgets, and disjoint signed-socket switch checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from random import Random

from check_one_exterior_parity_per_lifted_pivot import omissions_with_one_basis_error
from conditional_implication_moments import solve_gf2
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from one_exterior_parity_per_lifted_pivot import StarChecks
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from shared_quantum_phases import homogeneous_kernel, linear_combination


def omission_queries(side, actual=None):
    full = (1 << (2 * side)) - 1
    masks = [full ^ (1 << i) ^ (1 << (side + (i + shift) % side))
             for i in range(side) for shift in (0, 1)]
    if actual is not None:
        assert set(actual) == set(masks)
    columns = [sum(((mask >> j) & 1) << i for i, mask in enumerate(masks))
               for j in range(2 * side)]
    kernel = homogeneous_kernel(len(masks), columns)
    assert len(kernel) == 2
    distances = Counter()
    for bank in (0, side):
        for i, j in combinations(range(side), 2):
            pair = (1 << (bank + i)) | (1 << (bank + j))
            start = solve_gf2((column, (pair >> k) & 1) for k, column in enumerate(columns))
            assert start is not None
            lengths = []
            for choice in range(4):
                rep = start ^ linear_combination(kernel, choice)
                assert linear_combination(masks, rep) == pair
                lengths.append(rep.bit_count())
            separation = j - i
            assert sorted(lengths) == sorted((2 * separation, 2 * (side - separation), side, side))
            distances[min(lengths)] += 1
    return distances


def transcript_check():
    # With five labels per side, the two-step-separated A pair has distance four.
    side = 5
    masks = [1023 ^ (1 << i) ^ (1 << (side + (i + shift) % side))
             for i in range(side) for shift in (0, 1)]
    pair = (1 << 0) | (1 << 2)
    by_syndrome = {}
    for raw in range(1 << 10):
        checks = sum(((raw & mask).bit_count() % 2) << i for i, mask in enumerate(masks))
        target = (raw & pair).bit_count() % 2
        assert by_syndrome.setdefault(checks, target) == target
    assert len(by_syndrome) == 256
    events = 0
    for width in range(4):
        for positions in combinations(range(10), width):
            observed = sum(1 << p for p in positions)
            counts = Counter((syndrome & observed, bit) for syndrome, bit in by_syndrome.items())
            assert all(counts[t, b] == counts[t, 1-b] for t, b in counts)
            events += len(counts) // 2
    return len(by_syndrome), events


def connected_counts(original, selected):
    unseen = set(selected)
    while unseen:
        rows = {unseen.pop()}
        sites = set(original[next(iter(rows))])
        while True:
            touching = {j for j in unseen if sites.intersection(original[j])}
            if not touching:
                break
            unseen -= touching
            rows.update(touching)
            sites.update(v for j in touching for v in original[j])
        yield len(rows), len(sites)


def disjoint_switch_tests():
    width = 8
    base = tuple(range(1, width + 1))
    cases = Counter()
    for seed in range(24):
        rng = Random(seed + 904)
        lift = SocketLift((base, tuple(-v for v in base)), 6, 4, by_sign=True, rng=rng)
        original = tuple(tuple(row) for row in lift.labels)
        used = set()
        pool = [(a, b) for group in lift.groups.values() for a, b in combinations(group, 2)]
        rng.shuffle(pool)
        for first, second in pool:
            endpoints = set(lift.edge(first)) | set(lift.edge(second))
            if len(endpoints) == 4 and not (endpoints & used):
                lift.swap(first, second)
                used |= endpoints
                cases["switches"] += 1
        pre = [sum(1 << v for v in row) for row in original]
        post = [sum(1 << v for v in row) for row in lift.labels]
        for chosen in range(1, 1 << len(post)):
            cases["sets"] += 1
            after = linear_combination(post, chosen).bit_count()
            if after > 2:
                continue
            selected = [i for i in range(len(post)) if (chosen >> i) & 1]
            q = len(selected)
            before = linear_combination(pre, chosen).bit_count()
            assert before <= after + 2 * q
            components = list(connected_counts(original, selected))
            assert sum(r for _, r in components) <= (width // 2 + 1) * q + 1
            assert any(width * k - k - r + 1 >= (width // 2 - 2) * k for k, r in components)
            cases["small boundary"] += 1
            cases["changed boundary"] += int(before != after)
    assert cases["changed boundary"] and cases["switches"]
    return dict(cases)


def exposure_budget():
    # The same fixed-size lower bound follows from the original overlapping-cycle size check.
    degree = DEGREE
    copies = (100 * degree) ** 20
    c = (4 * degree) ** 32 * (64 * degree) ** 28
    delta = F(1, (1000 * degree) ** 3)
    assert (1024 * degree**2 * (2 * degree**7)**4) > copies
    assert c <= copies**3 and delta <= F(1, 120)
    assert c * delta**28 <= F(1, 4)
    # For k <= sqrt(L) each base is <= L^-11, otherwise <=1/4.
    assert F(4 * copies**2, copies**11) < F(1, 512)
    root = isqrt(copies)
    assert root > 4 * copies.bit_length() + 16
    return copies.bit_length(), (c * delta**28).denominator.bit_length()


if __name__ == "__main__":
    totals = Counter()
    for size in (3, 5, 7, 9):
        totals.update(omission_queries(size))
    physical = StarChecks(omissions_with_one_basis_error())
    distances = omission_queries(31, physical.masks.values())
    print("Same-side query distances on four finite families", dict(sorted(totals.items())))
    print("Pairs on the 26,040-row source and maximum classical/quantum queries",
          sum(distances.values()), max(distances), (max(distances) + 1) // 2)
    print("Uniform feasible oracle strings and balanced conditional transcripts", transcript_check())
    print("Actual same-type signed repairs and their boundary tests", disjoint_switch_tests())
    print("Tree-exposure sizing and exact geometric-tail check", exposure_budget())
