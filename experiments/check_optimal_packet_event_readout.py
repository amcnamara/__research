"""Exact likelihood-ratio prices for repeated raw-triple observations of one cell."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod

from check_succinct_signed_packets_for_circuit_acceptance import literal_weights
from optimal_address_averaged_packet_event import compile_event, minimum_rare_copies
from succinct_signed_packets_for_circuit_acceptance import PacketRing, block_weights, factors


def ratio_table(weights):
    active = PacketRing(0, lambda _: True)
    inactive = PacketRing(0, lambda _: False)
    # Evaluate all eight actual data rows in the predicate-dependent fourth cell.
    masses = []
    for ring in (active, inactive):
        rows = [ring.source_row(48 + i) for i in range(8)]
        sites = sorted({abs(lit) for row in rows for lit in row})
        assert len(sites) == 3
        at_words = []
        for z in range(8):
            values = {site: (z >> j) & 1 for j, site in enumerate(sites)}
            patterns = [sum((values[abs(lit)] ^ (lit < 0)) << j for j, lit in enumerate(row))
                        for row in rows]
            at_words.append(prod(weights[mask] for mask in patterns))
        masses.append(at_words)
    a, b = masses
    assert len(set(a)) == 1
    ratios = [inactive_mass / active_mass for active_mass, inactive_mass in zip(a, b)]
    mean = sum(b) / sum(a)
    assert ratios == [weights[z ^ 1] / weights[z] for z in range(8)]
    assert all(ratios[z] * ratios[z ^ 1] == 1 for z in range(8))
    assert mean == factors(weights)[1] > 1
    return ratios, mean


def lower_half(hist, mean, d):
    """Fractional knapsack applied to actual product atoms, including a split bin."""
    total = 8 ** d
    assert sum(hist.values()) == total
    assert sum(value * n for value, n in hist.items()) == total * mean ** d
    assert all(hist[value] == hist[1 / value] for value in hist)
    remaining = Fraction(total, 2)
    accepted_weight = Fraction()
    for value, n in sorted(hist.items()):
        take = min(n, remaining)
        accepted_weight += take * value
        remaining -= take
        if not remaining:
            break
    beta = accepted_weight / (total * mean ** d)
    mass_below = sum(n for value, n in hist.items() if value < 1)
    assert 2 * mass_below + hist[1] == total
    tie_policy = sum(n * value for value, n in hist.items() if value < 1) + Fraction(hist[1], 2)
    assert tie_policy == accepted_weight
    reflected_mass = sum(n * min(value, 1 / value) for value, n in hist.items())
    assert beta == reflected_mass / (2 * total * mean ** d)
    return beta


def first_strict_index(base, threshold):
    """Smallest d>=0 with base**d strictly above a rational threshold."""
    assert base > 1 and threshold >= 1

    def clears(d):
        return base.numerator ** d * threshold.denominator > threshold.numerator * base.denominator ** d

    low, high = 0, 1
    while not clears(high):
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if clears(mid):
            high = mid
        else:
            low = mid
    assert not clears(high - 1) and clears(high)
    return high


def thresholds(ratios, mean, stats):
    atom = min(range(8), key=ratios.__getitem__)
    best_base = mean / ratios[atom]
    single_atom_counts = Counter(ratios)
    hist = Counter({Fraction(1): 1})
    half = []
    for d in range(6):
        if d <= 3:
            explicit = Counter(prod((ratios[i] for i in sample), start=Fraction(1))
                               for sample in product(range(8), repeat=d))
            assert hist == explicit
            stats['individually enumerated labelled observations'] += sum(explicit.values())
        beta = lower_half(hist, mean, d)
        half.append(Fraction(1, 2) / beta)
        if d:
            assert half[d] > half[d - 1]
        free_active = Fraction(1, 8) ** d
        free_inactive = (ratios[atom] / (8 * mean)) ** d
        assert free_active / free_inactive == best_base ** d == mean ** d / min(hist)
        stats['distinct product bins in exact readouts'] += len(hist)
        stats['positive tie bins'] += bool(hist[1])
        stats['empty tie bins'] += not hist[1]
        if d == 1:
            for subset in range(1, 256):
                event = [r for z, r in enumerate(ratios) if subset >> z & 1]
                active_power = Fraction(len(event), 8)
                inactive_power = sum(event) / (8 * mean)
                assert active_power / inactive_power <= best_base
                if active_power == Fraction(1, 2):
                    assert inactive_power >= beta
                stats['one-copy nonempty deterministic events'] += 1
        if d < 5:
            new = Counter()
            for value, count in hist.items():
                for r, multiplicity in single_atom_counts.items():
                    new[value * r] += count * multiplicity
            hist = new

    results = {}
    for m in (0, 17, 249, 250, 251, 252, 253, 300, 501, 502, 503, 505, 750, 1000, 1250):
        threshold = 1 + 3 * (1 << m)
        half_d = next(d for d, factor in enumerate(half) if factor > threshold)
        free_d = first_strict_index(best_base, Fraction(threshold))
        assert half[half_d - 1] <= threshold < half[half_d]
        assert best_base ** (free_d - 1) <= threshold < best_base ** free_d
        assert free_d <= half_d
        # At zero accepting inputs the event has probability beta. With one
        # accepting input it has probability beta + (alpha-beta)/2**m.
        for ratio, success in ((half[half_d], True), (half[half_d - 1], False),
                               (best_base ** free_d, True), (best_base ** (free_d - 1), False)):
            assert (1 + (ratio - 1) / (1 << m) > 4) == success
            stats['adjacent strict mixture comparisons'] += 1
        results[m] = half_d, free_d
    assert results[300] == (2, 1) and results[1000] == (4, 2)
    # Exact rational equality must advance by one entire observation.
    for k in (1, 2, 3):
        assert first_strict_index(best_base, best_base ** k) == k + 1
        assert next(d for d, v in enumerate(half) if v > half[k]) == k + 1
        stats['strict rational endpoint comparisons'] += 2
    return results


def compiled_readouts(weights, ratios, mean, expected, stats):
    for d in range(3):
        samples = list(product(range(8), repeat=d))
        values = [prod((ratios[z] for z in sample), start=Fraction(1)) for sample in samples]
        ordered = sorted(values)
        for power in (Fraction(1, 37), Fraction(1, 8), Fraction(1, 2), Fraction(5, 7), Fraction(1)):
            event = compile_event(weights, d, power)
            wanted = len(samples) * power
            whole, remainder = divmod(wanted, 1)
            chosen_weight = sum(ordered[:whole])
            if remainder:
                chosen_weight += remainder * ordered[whole]
            beta = chosen_weight / (len(samples) * mean ** d)
            assert (event.active, event.inactive) == (power, beta)
            cut = ordered[whole if remainder else whole - 1]
            below = sum(value < cut for value in values)
            tie = (wanted - below) / values.count(cut)
            hits = [event.acceptance_probability(sample) for sample in samples]
            assert hits == [tie if value == cut else Fraction(value < cut) for value in values]
            assert (sum(hits) / len(samples), sum(h * v for h, v in zip(hits, values)) / sum(values)) == (power, beta)
            for count in range(5):
                assert event.averaged_probability(2, count) == (count * power + (4 - count) * beta) / 4
                stats['compiled address-average probabilities'] += 1
            stats['compiled per-observation tie probabilities'] += len(samples)
    for m, (_, d) in expected.items():
        if m >= 1:
            count, triple = minimum_rare_copies(weights, m)
            assert count == d and ratios[triple] == min(ratios)
            stats['compiled rare-event strict thresholds'] += 1


def lattice_control(stats):
    # For ratios 2 and 1/2 of equal active mass, the central bin controls the
    # correction within 5/3 for even d and 4/3 for odd d.
    for d in range(257):
        folded = sum(comb(d, j) * Fraction(1, 2 ** abs(d - 2 * j)) for j in range(d + 1))
        central = comb(d, d // 2)
        cap = Fraction(4 if d % 2 else 5, 3)
        assert central <= folded <= cap * central
        stats['lattice central-bin bounds'] += 1


def main():
    stats = Counter()
    tables = literal_weights(stats)
    cold = Fraction(1, 1 << 256)
    report = {}
    for mode in ('raw', 'bare', 'decorated'):
        assert tables[mode, cold] == block_weights(mode, cold)
        ratios, mean = ratio_table(tables[mode, cold])
        report[mode] = thresholds(ratios, mean, stats)
        compiled_readouts(tables[mode, cold], ratios, mean, report[mode], stats)
    assert [report[mode][251] for mode in report] == [(1, 1), (2, 1), (1, 1)]
    lattice_control(stats)
    for mode, pairs in report.items():
        print(mode, 'm: (half-power copies, unrestricted copies)',
              {m: pairs[m] for m in (250, 251, 252, 300, 502, 750, 1000, 1250)})
    for label, number in stats.items():
        print(number, label)


if __name__ == '__main__':
    main()
