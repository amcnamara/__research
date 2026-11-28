"""Exact finite controls for deterministic counting by backward cyclic updates."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from counting_subcritical_binary_updates import CyclicBinaryUpdates


BITS = (0, 1)


def literal_mass(n, weight, pins):
    return sum(weight(x) for x in product(BITS, repeat=n)
               if all(x[i] == bit for i, bit in pins.items()))


def gibbs_tables(neighbors, weight):
    """Clamp all other spins, then obtain the two heat-bath masses by substitution."""
    n = len(neighbors)
    tables = []
    for site, parents in enumerate(neighbors):
        table = []
        for index in range(1 << len(parents)):
            x = [0] * n
            for j, parent in enumerate(parents):
                x[parent] = index >> j & 1
            w0 = weight(x)
            x[site] = 1
            w1 = weight(x)
            table.append(F(w1, w0 + w1))
        tables.append(tuple(table))
    return tuple(tables)


def literal_map_checks(model, tables, neighbors, pins):
    """Reconstruct every unrestricted table entry using only the extracted maps."""
    entries = 0
    for site, parents in enumerate(neighbors):
        if site in pins:
            continue
        actions = model.actions[site]
        assert sum(a.mass for a in actions) == 1
        for a in actions:
            assert a.mass > 0 and set(a.parents).isdisjoint(pins)
            for j in range(len(a.parents)):
                assert any(((a.output_mask >> v) ^ (a.output_mask >> (v ^ (1 << j)))) & 1
                           for v in range(1 << len(a.parents)))
        for index, row in enumerate(tables[site]):
            word = {p: index >> j & 1 for j, p in enumerate(parents)}
            if any(word[p] != pins[p] for p in parents if p in pins):
                continue
            p1 = F(0)
            for a in actions:
                bits = sum(word[p] << j for j, p in enumerate(a.parents))
                p1 += a.mass * ((a.output_mask >> bits) & 1)
            assert p1 == row
            entries += 1
    return entries


def shared_history_checks():
    # A synthetic update circuit. Site 0 is fair, site 1 reads it with chance
    # 1/3, and site 2 takes their AND with chance 1/4. Both reads refer to
    # exactly the same site-0 update in this scan.
    neighbors = ((), (0,), (0, 1))
    tables = ((F(1, 2),), (F(0), F(1, 3)), (F(0), F(0), F(0), F(1, 4)))
    model = CyclicBinaryUpdates(neighbors, tables)
    p1 = sum(F(1, 2 * 3 * 4) for coin, copy, keep in product(BITS, range(3), range(4))
             if keep == 0 and coin and (copy == 0 and coin))
    assert p1 == F(1, 24)
    # Duplicating the shared coin on the second path gives the wrong 1/48.
    split = sum(F(1, 4 * 3 * 4) for a, b, copy, keep in product(BITS, BITS, range(3), range(4))
                if keep == 0 and a and (copy == 0 and b))
    assert split == p1 / 2
    intervals = [model.marginal_interval(2, cap) for cap in range(4)]
    assert intervals[0] == (0, 1) and intervals[1] == (0, F(1, 4))
    assert intervals[2][0] <= p1 <= intervals[2][1] and intervals[2][1] > intervals[2][0]
    assert intervals[3] == (p1, p1)
    for phase in range(-3, 6):
        assert model.marginal_interval(2, 3, phase=phase) == (p1, p1)
    for bit in BITS:
        pinned = model.with_pins({0: bit})
        expected = F(bit, 12)
        assert pinned.marginal_interval(2, 2) == (expected, expected)
        assert pinned.marginal_interval(0, 0) == (bit, bit)
    fixed = CyclicBinaryUpdates(((), (), ()), ((0,), (1,), (F(5, 7),)))
    for i, target in enumerate((0, 1, F(5, 7))):
        assert fixed.marginal_interval(i, 1) == (target, target)
    return len(intervals) + 9 + 4 + 3


def signed_cycle_checks():
    n = 4
    # One frustrated cycle and distinct fields. Reversing the given local bit
    # order at alternating sites tests the ordering of signed conditional tables.
    signs = (1, 0, 1, 1)
    fields = (F(5, 4), F(6, 5), F(7, 8), F(8, 9))

    def weight(x):
        return prod(fields[i] ** x[i] * F(11, 10) ** ((x[i] ^ x[(i+1) % n]) == signs[i])
                    for i in range(n))

    neighbors = ((3, 1), (2, 0), (1, 3), (0, 2))
    tables = gibbs_tables(neighbors, weight)
    model = CyclicBinaryUpdates(neighbors, tables)
    assert 0 < model.max_mean_reads < F(1, 4)
    entries = intervals = counts = 0
    for pins in ({}, {0: 1}, {2: 0}, {1: 0, 3: 1}, {0: 0, 2: 1, 3: 0}):
        pinned = model.with_pins(pins)
        entries += literal_map_checks(pinned, tables, neighbors, pins)
        z = literal_mass(n, weight, pins)
        for site in range(n):
            p1 = F(pins[site]) if site in pins else literal_mass(n, weight, pins | {site: 1}) / z
            previous = (F(0), F(1))
            for cap in (0, 1, 3, 5):
                lo, hi = pinned.marginal_interval(site, cap, phase=-1)
                assert previous[0] <= lo <= p1 <= hi <= previous[1]
                if site not in pins and cap == 1:
                    assert hi - lo < 1
                previous = lo, hi
                intervals += 1
        lo, hi = pinned.partition_interval(weight, F(1, 16))
        assert 0 < lo <= z <= hi <= F(17, 16) * lo
        counts += 1
    return entries, intervals, counts


def rare_prefix_count():
    # The two low-probability alternatives are much smaller than the requested
    # accuracy. Conditioning on the larger branch gives a well-scaled product.
    big = 1 << 96
    seen = []

    def weight(word):
        seen.append(tuple(word))
        return (big if word[0] == 0 else 1) * (big if word[1] == 1 else 1)

    product_model = CyclicBinaryUpdates(((), ()), ((F(1, big+1),), (F(big, big+1),)))
    lo, hi = product_model.partition_interval(weight, F(1, 64))
    assert 0 < lo <= (big+1)**2 <= hi <= F(65, 64) * lo
    assert seen == [(0, 1)]
    return 1


def six_site_correction():
    """A synthetic weak six-spin private factor near a binary cycle background."""
    n = 6
    tau = F(1, 256)
    mark = (1, 1, 0, 1, 0, 1)

    def weight(x):
        # The second hidden state carries one defect at the marked word and
        # two elsewhere. Summing the two actual private weights gives H(x).
        private = sum(tau ** (bit * (1 + (tuple(x) != mark))) for bit in BITS)
        return private * F(3, 2) ** sum(x[i] == x[(i+1) % n] for i in range(n))

    neighbors = tuple(tuple(j for j in range(n) if j != i) for i in range(n))
    tables = gibbs_tables(neighbors, weight)
    model = CyclicBinaryUpdates(neighbors, tables)
    entries = literal_map_checks(model, tables, neighbors, {})
    base = F(9, 13)
    delta = 9 * (1 + tau) / (4 * (1 + tau*tau) + 9 * (1 + tau)) - base
    assert 0 < delta < tau / 4
    support = Counter()
    for a in model.actions[0]:
        support[len(a.parents)] += a.mass
    assert support == {0: 1 - F(5, 13) - delta, 2: F(5, 13), 5: delta}
    assert F(10, 13) + 5 * delta <= model.max_mean_reads < F(4, 5)
    pins = {1: 1, 2: 0, 3: 1, 4: 0}
    intervals = 0
    for evidence in ({}, pins, pins | {5: 1}):
        pinned = model.with_pins(evidence)
        z = literal_mass(n, weight, evidence)
        truth = literal_mass(n, weight, evidence | {0: 1}) / z
        previous = (0, 1)
        for cap in (1, 3, 5):
            lo, hi = pinned.marginal_interval(0, cap)
            assert previous[0] <= lo <= truth <= hi <= previous[1]
            previous = lo, hi
            intervals += 1
        if not evidence:
            assert hi - lo < F(5, 13) + delta
        elif len(evidence) == 5:
            assert lo == hi == truth
    return entries, intervals, delta


def main():
    shared = shared_history_checks()
    entries, intervals, counts = signed_cycle_checks()
    counts += rare_prefix_count()
    more_entries, more_intervals, delta = six_site_correction()
    print(f"{shared} shared-history and boundary checks, {entries + more_entries} literal heat-bath entries, "
          f"{intervals + more_intervals} stationary enclosures, {counts} partition intervals; "
          f"six-site five-parent mass {delta}")


if __name__ == "__main__":
    main()
