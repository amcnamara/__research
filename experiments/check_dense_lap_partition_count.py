"""Compare deterministic seam counts with printed native masses on small hosts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_walls_on_three_frustrated_triangle_laps import layout
from four_phase_native_triangle_laps import FourPhaseLaps, PhaseGas, SUPPORT_RATE, VACANCY_WIDTH
from four_phase_threshold_counts import phase_counts
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from dense_lap_partition_count import (
    combine_chart_intervals, endpoint_names, gas_partition_interval, partition_interval,
    marked_chart_interval, retained_seam_interval, seam_average, seam_chart_interval,
)
from pinned_dense_lap_counts import pinned_partition_interval


def start_flips(law):
    return tuple(sum(bit << (j * law.n) for j, bit in enumerate(bits))
                 for bits in product(range(2), repeat=3))


def native_seam(law, b, h):
    """Multiply the three omitted incoming charges and six omitted helper factors."""
    weight = Fraction(1)
    for first in range(0, law.length, law.n):
        left = (first - 1) % law.length
        old_b, new_b = (b >> left) & 1, (b >> first) & 1
        if old_b == new_b:
            weight *= law.half_wall
        elif ((h >> first) & 1) == new_b:
            weight *= law.t
        for i in (first, first + 1):
            j = (i - 1) % law.length
            if ((h >> j) & 1, (h >> i) & 1) == law.helper_corners[j]:
                weight *= (1 + law.t) / 2
    return weight


def endpoint_controls(law):
    names = set(endpoint_names(law))
    expected = {law.order[(j + d) % law.length] // 3
                for j in range(0, law.length, law.n) for d in (-1, 0, 1)}
    assert names == expected

    def check(labels):
        b, h = law.packed(labels)
        opened = law.weight(b, h, "open")
        total = 0
        for flip in start_flips(law):
            corrected = native_seam(law, b, h ^ flip)
            assert opened * corrected == law.weight(b, h ^ flip, "printed")
            total += corrected
        assert seam_average(law, labels) == total / 8
        assert seam_average(law, {u: labels[u] for u in names}) == total / 8

    for phase in range(4):
        for v in sorted(names):
            for a in range(32):
                labels = [8 * phase] * law.n
                labels[v] = a
                check(labels)
    rng = Random(7433 + law.n)
    for _ in range(64):
        check([rng.randrange(32) for _ in range(law.n)])
    return 8 * (4 * len(names) * 32 + 64)


def signed_join_controls():
    order = layout(4, 73)
    rng = Random(715)
    corners = tuple(product(range(2), repeat=2))
    checked = 0
    for start in (0, 4, 8):
        for left, right in product(corners, repeat=2):
            signing = [(0, 0)] * len(order)
            signing[start-1], signing[start] = left, right
            law = FourPhaseLaps(order, helper_corners=signing)
            floor = (law.half_wall * (1 + law.t) / 2)**3
            for _ in range(8):
                labels = [rng.randrange(32) for _ in range(law.n)]
                b, h = law.packed(labels)
                expected = sum(law.weight(b, h ^ mask, "printed") for mask in start_flips(law))
                expected /= 8 * law.weight(b, h, "open")
                assert floor <= seam_average(law, labels) == expected
                checked += 1

    # All three joins have a wall. Each of their two start values triggers
    # exactly one helper, attaining the geometric-mean lower bound.
    labels = (0, 0, 16, 8)
    b, h = law.packed(labels)
    signing = [(0, 0)] * len(order)
    for start in (0, 4, 8):
        before = (start-1) % law.length
        assert ((b >> before) & 1) == ((b >> start) & 1)
        signing[before] = ((h >> before) & 1, 0)
        signing[start] = (1, (h >> (start+1)) & 1)
    sharp = FourPhaseLaps(order, helper_corners=signing)
    assert seam_average(sharp, labels) == floor
    return checked


def signed_count_guards():
    order = layout(4, 73)
    signing = [(0, 0)] * len(order)
    signing[2] = (1, 1)
    law = FourPhaseLaps(order, helper_corners=signing)
    # Even equal unit empty weights do not put a signed input in this theorem.
    assert law.empty_weights == (1, 1, 1, 1)
    gas = PhaseGas(law, 0)
    eps = Fraction(1, 4)
    intervals = [(1, 1)] * 4
    operations = [
        lambda: partition_interval(law, eps),
        lambda: partition_interval(law, Fraction(1, 1 << 256)),
        lambda: pinned_partition_interval(law, eps, {0: 0}, {0: 1}),
        lambda: retained_seam_interval(gas, 0, eps),
        lambda: seam_chart_interval(gas, 0, eps),
        lambda: marked_chart_interval(gas, 0, eps, {0}, lambda labels: 1),
        lambda: combine_chart_intervals(law, intervals, intervals),
    ]
    for operation in operations:
        try:
            operation()
        except ValueError as error:
            assert "positive helper" in str(error)
        else:
            raise AssertionError("unsigned partition entry point accepted a signed law")
    # A single already-certified gas uses its own rates and its own empty unit.
    # Those native cold bounds cannot be applied to a warm model.
    signing = [(0, 1)] * len(order)
    native = PhaseGas(FourPhaseLaps(order, helper_corners=signing), 0)
    warm = PhaseGas(FourPhaseLaps(order, penalty_bits=2, helper_corners=signing), 0)
    graph = frozenset({0})
    lo, hi = gas_partition_interval(native, graph, eps)
    assert lo <= 1 + native.component_mass(graph) <= hi
    assert 1 + warm.component_mass(graph) == Fraction(7, 4)
    try:
        gas_partition_interval(warm, graph, eps)
    except ValueError as error:
        assert "256" in str(error)
    else:
        raise AssertionError("native gas interval accepted a two-bit penalty")
    return len(operations) + 1


def component_sizes(ports, support, seam):
    """Return the sizes of the largest component and the largest meeting the seam."""
    unseen = set(support)
    largest = touched = 0
    while unseen:
        found = todo = {unseen.pop()}
        while todo:
            todo = unseen.intersection(set().union(*(ports[v] for v in todo)))
            unseen.difference_update(todo)
            found = found | todo
        largest = max(largest, len(found))
        if found & seam:
            touched = max(touched, len(found))
    return largest, touched


def enumerated_gas(gas):
    """Enumerate every allowed label, grading by occupied size and largest seam component."""
    law = gas.law
    seam = set(endpoint_names(law))
    sites = sorted(gas.host)
    totals = Counter()
    assignments = 0
    for size in range(len(sites) + 1):
        for support in combinations(sites, size):
            largest, touched = component_sizes(law.ports, support, seam)
            if 2 * largest > law.n:
                continue
            labels = [gas.baseline] * law.n
            for choices in product(*(gas.options[v] for v in support)):
                for v, a in zip(support, choices, strict=True):
                    labels[v] = a
                b, h = law.packed(labels)
                totals["open", size, touched, law.exponents(b, h, "open")] += 1
                for flip in start_flips(law):
                    totals["printed", size, touched, law.exponents(b, h ^ flip, "printed")] += 1
                assignments += 1
    masses = Counter()
    for (mode, size, touched, energy), count in totals.items():
        denominator = law.integer_scale * (8 if mode == "printed" else 1)
        masses[mode, size, touched] += Fraction(count * law.integer_weight(*energy), denominator)
    return masses, assignments


def total(masses, mode, *, cutoff=None, max_size=None):
    return sum(weight for (m, size, touched), weight in masses.items()
               if m == mode and (cutoff is None or touched <= cutoff)
               and (max_size is None or size <= max_size))


def encloses(interval, actual):
    lo, hi = interval
    assert 0 <= lo <= actual <= hi


def component_controls(law, gas, cutoffs):
    masses, assignments = enumerated_gas(gas)
    full = total(masses, "printed")
    open_mass = total(masses, "open")
    tight = Fraction(1, 1 << 300)
    gas_interval = gas_partition_interval(gas, gas.host, tight)
    encloses(gas_interval, open_mass)
    seam = set(endpoint_names(law)) & gas.host
    cap = min(law.n // 2, len(gas.host))
    for cutoff in cutoffs:
        kept = total(masses, "printed", cutoff=cutoff)
        truncated = retained_seam_interval(gas, cutoff, tight)
        encloses(truncated, kept)
        assert truncated[1] <= (1 + tight) * truncated[0]
        full_interval = seam_chart_interval(gas, cutoff, tight)
        encloses(full_interval, full)
        tail = sum(36 ** (s - 1) * min(31 ** s * law.t, SUPPORT_RATE ** s)
                   for s in range(cutoff + 1, cap + 1))
        assert full - kept <= open_mass * len(seam) * tail
        if cutoff >= cap or not seam:
            assert kept == full
        elif cutoff == 0 and seam:
            assert kept < full
    surplus = full - total(masses, "printed", max_size=(law.n - 1) // 2)
    assert 0 <= surplus <= open_mass * min(Fraction(3, 4) ** law.n, 2 * VACANCY_WIDTH)
    assert surplus <= 2 ** law.n * SUPPORT_RATE ** (law.n // 2)
    return masses, assignments, gas_interval


def sum_all_charts(law):
    sectors = phase_counts(law, "printed")
    observed = Fraction(sum(sectors.values()), law.integer_scale) * law.unit
    assert observed == BlockWindowLaw(law.literal).full_mass()
    open_residual = Fraction(phase_counts(law, "open")[None], 8 * law.integer_scale)
    assert 0 < open_residual <= Fraction(1, 32 ** law.n)
    seams, opens = [], []
    assignments = 0
    for phase in range(4):
        gas = PhaseGas(law, phase)
        masses, count, open_interval = component_controls(law, gas, (0, 1, 2))
        assignments += count
        strict = total(masses, "printed", max_size=law.n // 2 - 1)
        assert 8 * strict * law.integer_scale == sectors[phase]
        assert total(masses, "printed") > strict
        full = total(masses, "printed")
        seams.append((full, full))
        opens.append(open_interval)
    joint = combine_chart_intervals(law, seams, opens)
    encloses(joint, observed)
    for epsilon, exact in ((Fraction(1, 4), False), (Fraction(1, 1 << 128), True)):
        interval = partition_interval(law, epsilon)
        encloses(interval, observed)
        assert interval[1] <= (1 + epsilon) * interval[0]
        assert (interval[0] == interval[1]) == exact
    return assignments


def partial_hosts(law):
    seam = set(endpoint_names(law))
    interior = set(range(law.n)) - seam
    adjacent = next((v, w) for v in sorted(seam) for w in sorted(interior) if w in law.ports[v])
    separated = next((v, w) for v in sorted(seam) for w in sorted(interior) if w not in law.ports[v])
    hosts = ((adjacent[0],), (adjacent[1],), adjacent, separated)
    assignments = 0
    for sites in hosts:
        for phase in range(4):
            gas = PhaseGas(law, phase)
            gas.host = frozenset(sites)
            _, count, _ = component_controls(law, gas, range(len(sites) + 1))
            assignments += count
    return len(hosts) * 4, assignments


if __name__ == "__main__":
    four = FourPhaseLaps(layout(4, 73))
    eight = FourPhaseLaps(layout(8, 73))
    print("Printed versus open microscopic seam factors", endpoint_controls(four) + endpoint_controls(eight))
    print("Signed join averages, sharp three-wall fixture and unsigned count guards",
          signed_join_controls(), signed_count_guards())
    print("Complete chart labelings checked against the five exact native sectors", sum_all_charts(four))
    print("Induced hosts and labelings including adjacent and separated interior sites", partial_hosts(eight))
