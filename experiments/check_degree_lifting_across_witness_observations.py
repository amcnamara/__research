"""Test ordinary-degree lifting on occupied fibers and actual numbered inputs."""

from collections import Counter
from itertools import combinations, product
from random import Random

from affine_clause_projections import rank, syndrome
from check_sat_loss_at_five_row_junctions import print_native
from clause_verifier_states_modulo_original_rows import print_verifier, provisional_verifier
from composed_degree_of_shared_boolean_gates import (
    add, defining_rows, multiply, native_images, raw_names, row_failure, value,
)
from degree_lifting_across_witness_observations import (
    degree, first_refutation_degree, observation_cells, specialize_sites,
)


def parity_and_nonlinear_partitions():
    stats = Counter()
    for n in range(2, 5):
        for count in range(min(n, 3)+1):
            for rows in combinations(range(1 << n), count):
                answers = [syndrome(x, rows) for x in range(1 << n)]
                support = {0}
                for row in rows:
                    support |= {m ^ row for m in support}
                for prime in (2, 3, 5):
                    cells = observation_cells(n, answers, prime)
                    expected = rank(rows) if prime == 2 else max(m.bit_count() for m in support)
                    assert len(cells) == 1 << rank(rows)
                    total = {}
                    for words, indicator in cells.values():
                        assert degree(indicator) == expected
                        assert len(words) << expected >= 1 << n
                        total = add(total, indicator, prime)
                        stats["occupied signed parity cells"] += 1
                    assert total == {0: 1}
    n = 3
    other = [int((x & 7).bit_count() >= 2) for x in range(8)]
    for table, prime in product(range(256), (2, 3, 5)):
        answers = [(table >> x & 1, other[x]) for x in range(8)]
        cells = observation_cells(n, answers, prime)
        maximum = max(degree(indicator) for _, indicator in cells.values())
        assert len(cells) <= 1 << maximum
        for chosen in range(1 << len(cells)):
            lookup = {}
            for i, (_, indicator) in enumerate(cells.values()):
                if chosen >> i & 1:
                    lookup = add(lookup, indicator, prime)
            assert degree(lookup) <= maximum
            stats["nonlinear answer lookups"] += 1
    return stats


def native_weighted_premises():
    source = [(1, -2, 3), (-3, 4, -5), (5, -6, 1), (-5, 2, 6)]
    n = 6
    sensors = [((0, 2, 4), 150), ((1, 2, 5), 232), ((0, 3), 8)]
    answers = []
    for word in range(1 << n):
        answers.append(tuple(table >> sum((word >> v & 1) << j for j, v in enumerate(sites)) & 1
                             for sites, table in sensors))
    stats = Counter()
    for mode, anchor, prime in product(range(2), range(2), (2, 3, 5)):
        old = native_images(source, mode, anchor, prime)
        _, count, blocks = print_native(source, mode)
        assert len(old) == count
        scanner_rows, addresses, _ = print_verifier(count, source)
        scan = provisional_verifier(old, source, prime)
        assert scan[addresses[-1][0]] == {0: 1}
        raw = raw_names(n)
        canonical = [row_failure(raw, row, prime) for row in source]
        for answer, (words, indicator) in observation_cells(n, answers, prime).items():
            for block, old_failure in zip(blocks, canonical):
                actual = [multiply(indicator, row_failure(old, c, prime), prime) for c in block]
                allowed = multiply(indicator, old_failure, prime)
                assert [f for f in actual if f] == ([allowed] if allowed else [])
                stats["weighted original numbered rows"] += len(actual)
            for j, row in enumerate(scanner_rows):
                actual = multiply(indicator, row_failure(scan, row, prime), prime)
                if actual:
                    assert j >= 3
                    assert actual == multiply(indicator, canonical[(j-3)//54], prime)
                stats["weighted full verifier rows"] += 1
            sensed = list(scan)
            for (sites, table), bit in zip(sensors, answer):
                address = len(sensed)
                sensed.append({0: 1} if bit else {})
                for row in defining_rows(sites, table, address):
                    failed = row_failure(sensed, row, prime)
                    assert not multiply(indicator, failed, prime)
                    stats["nonzero sensor premises before weighting"] += bool(failed)
                    stats["weighted sensor premises"] += 1
            assert all(value(indicator, x, prime) == int(x in words) for x in range(1 << n))
    assert stats["nonzero sensor premises before weighting"]
    return stats


def split_corner_system():
    """All eight forbidden triples, split with private variables and a shared pad."""
    rows = []
    for j, signs in enumerate(product((-1, 1), repeat=3)):
        a, b, c = (s*(i+1) for i, s in enumerate(signs))
        helper, pad = j+4, 12
        rows.extend(((a, b, helper), (c, -helper, pad), (c, -helper, -pad)))
    return rows


def actual_closure_controls():
    stats = Counter()
    clauses = split_corner_system()
    n = 12
    assert all(len(set(map(abs, row))) == 3 for row in clauses)
    assert all(any(all((x >> (abs(l)-1) & 1) == int(l < 0) for l in row)
                   for row in clauses) for x in range(1 << n))
    for p in (2, 3, 5):
        axioms = [row_failure(raw_names(n), r, p) for r in clauses]
        assert first_refutation_degree(n, axioms, p) == 4
        for site, bit in product(range(2), range(2)):
            restricted = [specialize_sites(f, 1 << site, bit << site, p) for f in axioms]
            assert first_refutation_degree(n, restricted, p) == 3
            stats["sharp fixed-width hard-cell degrees"] += 1
        for v in range(1, 5):
            corners = [row_failure(raw_names(v), tuple((1-2*b)*(i+1) for i, b in enumerate(bits)), p)
                       for bits in product(range(2), repeat=v)]
            assert first_refutation_degree(v, corners, p) == v
            assert first_refutation_degree(v, corners[:-1], p) is None
            stats["complete and satisfiable closure controls"] += 2
        # One subcube has a unit contradiction; the other has the split core.
        switch = {1 << n: 1}
        inactive = add({0: 1}, switch, p, -1)
        gated = [multiply(f, switch, p) for f in axioms]
        gated.extend(multiply(inactive, f, p) for f in ({1: 1}, add({0: 1}, {1: 1}, p, -1)))
        branch_degrees = [first_refutation_degree(n+1, [specialize_sites(f, 1 << n, b << n, p)
                                                        for f in gated], p) for b in (0, 1)]
        original = first_refutation_degree(n+1, gated, p)
        assert branch_degrees == [1, 4] and original == 4
        stats["asymmetric original and leaf degrees"] += 3
    return stats


def multiplication_and_partition():
    rng = Random(3013)
    stats = Counter()
    for p in (2, 3, 5, 7):
        n = 6
        # The second observation depends on the first. The last branch can stop early.
        answers = []
        for x in range(1 << n):
            first = x & 1
            second = x >> (2 if first else 1) & 1
            third = (x >> (4 if first else 3) & 1) if second else None
            answers.append((first, second, third))
        cells = observation_cells(n, answers, p)
        assert sorted(degree(i) for _, i in cells.values()) == [2, 2, 3, 3, 3, 3]
        for _, indicator in cells.values():
            cut = degree(indicator)
            for _ in range(24):
                f, g = [{mask: 1+rng.randrange(p-1) for mask in rng.sample(range(1 << n), 6)}
                        for _ in range(2)]
                a = rng.randrange(p)
                lifted = multiply(indicator, f, p)
                assert multiply(indicator, add(f, g, p, a), p) == add(lifted, multiply(indicator, g, p), p, a)
                for i in range(n):
                    variable = {1 << i: 1}
                    left = multiply(indicator, multiply(variable, f, p), p)
                    assert left == multiply(variable, lifted, p)
                    assert degree(left) <= cut+degree(f)+1
                    stats["weighted PC inference checks"] += 1
                stats["weighted PC inference checks"] += 1
    return stats


if __name__ == "__main__":
    for test in (parity_and_nonlinear_partitions, native_weighted_premises,
                 actual_closure_controls, multiplication_and_partition):
        result = test()
        print(", ".join(f"{count:,} {name}" for name, count in result.items()), flush=True)
