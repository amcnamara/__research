"""Check the exact distance and the marked shortest-path bound on printed split inputs."""

from itertools import product
from math import comb
from random import Random

from active_core_sets_on_the_split_expander import EXPECTED, drops
from anchored_independent_center_trap import zero_gauge
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def fiber_savings():
    states = 0
    constants = []
    for pattern in EXPECTED:
        coefficients = tuple(2*int(bit) - 1 for bit in pattern)
        d = len(pattern)
        bound = max(sum(coefficients[(i+j) % d] for j in range(length))
                    for i in range(d) for length in range(1, d))
        assert sum(coefficients) <= 0
        for word in product(range(2), repeat=d):
            assert sum(c*x for c, x in zip(coefficients, word)) <= bound*drops(word)
            states += 1
        constants.append(bound)
    assert constants == [1, 2, 2, 1, 1]
    return states


def residual_target(model, k, r):
    word = [0]*model.clones
    for i in range(r):
        guard = model.fibers[4*k + 3*i + 1]
        for v in guard[6:8]:
            word[v-1] = 1
    return word


def check_shortest_paths():
    rng = Random(85728)
    targets = prefixes = slots = 0
    for k in (4, 7, 12):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        gauge = zero_gauge(model.printed)[0]
        start = [gauge[i+1] for i in range(model.clones)]
        assert sum(start) == 20*k
        for r in range(k+1):
            goal = residual_target(model, k, r)
            distance = sum(a != b for a, b in zip(start, goal))
            assert distance == 20*k - 2*r
            for pads in ((0, 0), (1, 1), (0, 1)):
                full = goal + [pads[i%2] for i in range(model.sites-model.clones)]
                assert sum(failed(row, full) for row in model.printed) == r
            assert not any(failed(row, goal) for row in model.effective[:model.work_count])
            targets += 1
            current = start.copy()
            for m in range(distance, 0, -1):
                bad = [row for row in model.effective if failed(row, current)]
                move = [abs(v)-1 for row in bad for v in row
                        if current[abs(v)-1] != goal[abs(v)-1]]
                # Three genuine choices also for a failed cycle (its third moves a pad).
                assert 2*len(bad) >= 2*r + m
                assert len(move) * (m + 2*r) >= len(bad) * m
                pos = rng.choice(move)
                current[pos] ^= 1
                prefixes += 1
                slots += 3*len(bad)
            assert current == goal
            assert comb(20*k, 2*r) == comb(20*k, distance)
    return targets, prefixes, slots


if __name__ == "__main__":
    print("Fiber masks:", fiber_savings())
    print("Printed targets, native prefixes and marked choices:", *check_shortest_paths())
