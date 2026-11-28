"""Exact lower enclosures for native Q cores with their two receiver bits."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from active_core_sets_on_the_split_expander import EXPECTED
from split_core_transmission_first_visits import fiber_kernel


WIDTH = 6
SIZE = 1 << WIDTH
RATE = 16
SCALE = 1 << 44
OUTLETS = (4, 5)


def comparison_rows():
    neutral = fiber_kernel(WIDTH, (), ())
    rows = []
    for shields in range(4):
        for word, native in enumerate(neutral):
            state = shields * SIZE + word
            moves = Counter({shields * SIZE + nxt: weight for nxt, weight in native.items()})
            for lane, outlet in enumerate(OUTLETS):
                weight = 1 << lane
                if shields & weight:
                    moves[state - weight * SIZE] += 1
                elif word & (1 << outlet):
                    moves[state - (1 << outlet)] += 1
                    moves[state + weight * SIZE] += 2
            assert sum(moves.values()) <= RATE
            moves[state] += RATE - sum(moves.values())
            rows.append(tuple(moves.items()))
    return rows


def survival_enclosure(rows, initial, steps):
    """Fixed-point floors of the discrete uniformization, for every initial word."""
    values = [int(i % SIZE != 0) * SCALE for i in range(len(rows))]
    columns = {i: [] for i in initial}
    for step in range(steps + 1):
        for i in initial:
            columns[i].append(values[i])
        if step < steps:
            values = [sum(w * values[j] for j, w in row) // RATE for row in rows]
    return columns


def continuous_lower(discrete, clock_time):
    """Truncate the positive numerator and enclose the exponential above."""
    x = F(RATE * clock_time, 3)
    degree = len(discrete) - 1
    assert x < degree + 2
    weight = F(1)
    numerator = F(0)
    denominator = F(0)
    for j, value in enumerate(discrete):
        numerator += weight * value
        denominator += weight
        weight *= x / (j + 1)
    denominator += weight / (1 - x / (degree + 2))
    return numerator / (SCALE * denominator)


def local_clock_checks():
    """One incoming native row and the two state-permuted receiver death clocks."""
    count = 0
    for lower, native, shield, x, y, nx, ny in product(range(2), repeat=7):
        if lower > native or shield > (x | y):
            continue
        for mark in ("tail", "head0", "head1", "death0", "death1"):
            q, Q, s = lower, native, shield
            head = [x, y]
            if mark == "tail":
                if not s:
                    q = 0
                if not any(head):
                    Q = 0
            elif mark.startswith("head"):
                slot = int(mark[-1])
                if q:
                    s = 1
                if Q and not any(head):
                    head[slot] = 1
            else:
                slot = int(mark[-1])
                primary = int(not x and y)
                if slot == 0:
                    s = 0
                core = primary ^ slot
                if not (nx, ny)[core]:
                    head[core] = 0
            assert q <= Q and s <= int(any(head))
            count += 1
    return count


def check_native_roles():
    from random import Random
    from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
    from walking_after_mandatory_occurrence_splitting import SplitRows

    k = 16
    base = frontend(k, oriented_graph(k, Random(84637)))
    model = SplitRows(base)
    position = {v: (i, j) for i, vs in model.fibers.items() for j, v in enumerate(vs)}
    receivers = set()
    for row in model.effective[model.work_count - 4*k:model.work_count]:
        tail, x, y = (position[abs(v)] for v in row)
        assert row[0] < 0 < min(row[1:])
        assert tail[0] > 2*k and tail[1] in OUTLETS
        assert x[0] <= 2*k and y[0] == x[0] + 1 and x[1] == y[1] in range(3, 7)
        assert x not in receivers and y not in receivers
        receivers.update((x, y))
    return len(receivers)


def schedule_bounds():
    start = sum(int(bit) << j for j, bit in enumerate(EXPECTED[1]))
    assert start == 50
    rows = comparison_rows()
    columns = survival_enclosure(rows, (start, SIZE - 1), 340)
    # The stated site bounds use two independent canonical Q cores.
    cp = [continuous_lower(columns[start], t) for t in range(2, 29)]
    site = [1 - (1 - p)**2 for p in cp]
    assert site[-1] > F(50547, 100000)
    floor = [F(99, 100) * p - F(1, 5000) for p in site]
    assert min(floor) > F(1, 2)
    integral = floor[0] / 4 + sum(floor[1:])
    assert integral > F(1809, 100)
    # Positive Taylor terms certify the time to the first 13k printed steps.
    # (1/2) log(26.98/.98) < 1.7.
    term = F(1)
    exp_lower = term
    for j in range(1, 12):
        term *= F(17, 5*j)
        exp_lower += term
    assert exp_lower > F(2698, 98)
    full = continuous_lower(columns[SIZE - 1], 28)
    assert full > F(6848, 10000)
    return len(rows), len(site), site[-1], full, integral


if __name__ == "__main__":
    states, times, canonical, full_core, integrated = schedule_bounds()
    print("Literal order comparisons and receiver occurrences:", local_clock_checks(), check_native_roles())
    print("Comparison states and rational time bounds:", states, times)
    print("Canonical two-core survival through 28 (lower):", float(canonical))
    print("Full single-core survival through 28 (lower):", float(full_core))
    print("Integrated step intensity after time 7/4 (lower, per k):", float(integrated))
