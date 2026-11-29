"""Exercise the actual separated socket switches and the ternary boundary calculation."""

from collections import Counter
from itertools import combinations
from random import Random

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift, ball
from repeated_star_parities_in_the_signed_socket_lift import disjoint_repairs, sizing


BASE = ((1, 2, 3, 4), (-1, -2, -3, -4))


def repair_geometry():
    completed = rejected = switched = distance_checks = 0
    for copies, seed in ((256, 3), (512, 811), (512, 41), (1024, 13), (2048, 91)):
        lift = SocketLift(BASE, copies, 2, by_sign=True, rng=Random(seed))
        original = {v: set(neighbors) for v, neighbors in lift.graph.items()}
        labels = tuple(tuple(row) for row in lift.labels)
        repairs = disjoint_repairs(lift, 4, 128, separated=True)
        if repairs is None:
            assert original == lift.graph and labels == tuple(tuple(row) for row in lift.labels)
            rejected += 1
            continue
        footprints = []
        for first, second in repairs:
            i, a = first
            j, b = second
            assert BASE[i // copies][a] == BASE[j // copies][b]
            assert labels[i][a] == lift.labels[j][b] and labels[j][b] == lift.labels[i][a]
            footprints.append({~i, ~j, labels[i][a], labels[j][b]})
        for graph in (original, lift.graph):
            for i, footprint in enumerate(footprints):
                near = ball(graph, footprint, 4)
                for other in footprints[:i]:
                    assert other.isdisjoint(near)
                    distance_checks += 1
        assert not any(lift.on_short_cycle(port, 4) for pool in lift.groups.values() for port in pool)
        switched += len(repairs)
        completed += 1
    assert completed and switched and rejected
    return completed, rejected, switched, distance_checks


def selected_rows():
    rng = Random(30351)
    tests = Counter()
    for _ in range(18):
        lift = SocketLift(BASE, 3, 2, by_sign=True, rng=rng)
        original = tuple(tuple(row) for row in lift.labels)
        first, second = next((p, q) for pool in lift.groups.values() for p, q in combinations(pool, 2)
                             if lift.edge(p)[1] != lift.edge(q)[1])
        lift.swap(first, second)
        for mask in range(1, 1 << (2 * len(original))):
            pivots, before, after = Counter(), Counter(), Counter()
            changes = 0
            for i, row in enumerate(original):
                for j in range(2):
                    if (mask >> (2 * i + j)) & 1:
                        pivots[i] += 1
                        for slot in (2*j, 2*j + 1):
                            before[row[slot]] += 1
                            after[lift.labels[i][slot]] += 1
                            changes += int(row[slot] != lift.labels[i][slot])
            q = mask.bit_count()
            p = sum(n % 2 for n in pivots.values())
            exterior_odd = sum(n % 2 for n in after.values())
            boundary = p + exterior_odd
            vertices = len(pivots) + len(before)
            assert 2 * len(pivots) <= q + p
            assert 2 * vertices <= 3 * q + boundary + 2 * changes
            tests["row sets"] += 1
            if 2 * boundary <= q and 16 * changes <= q:
                assert 16 * vertices <= 29 * q
                tests["dense witnesses"] += 1
    assert tests["dense witnesses"]
    return dict(tests)


def sizes():
    degree = DEGREE
    ports = 2**30 * (4 * degree)**2
    envelope = (100 * degree)**10
    delta_denominator = (100 * degree)**64
    assert ports**16 * (4 * degree)**3 < envelope**16
    assert (4 * envelope)**16 < delta_denominator**3
    results = []
    for base, power in ((17, 4), (1 << 30000, 5)):
        copies, girth, budget = sizing(base, 60 * base, separated=True, replication_power=power)
        assert girth >= 256 and copies >= max((100 * degree)**4096, base**power)
        near = 2 * degree**(2*girth + 3)
        assert 1024 * base * degree**2 * near**4 < copies
        assert 3 * degree * budget * (2 * degree**(girth + 2)) < copies
        assert envelope**64 <= copies
        # The contribution from each connected witness with k <= 31 pays two collisions.
        assert (512 * 2 * 31 * ports**31 * (124 * degree)**2)**4 < copies**3
        assert copies // delta_denominator > 8 * girth
        results.append((base.bit_length(), copies.bit_length(), girth))
    return results


if __name__ == "__main__":
    print("Completed and rejected layouts, spaced switches and checked separations", repair_geometry())
    print("Original partial-port boundary accounting", selected_rows())
    print("Replication and exposure budgets (bit lengths and girth cutoffs)", sizes())
