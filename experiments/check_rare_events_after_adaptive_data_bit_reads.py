"""Exact active/inactive contrast of classical bit probes to copies at one address."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm, prod

from optimal_address_averaged_packet_event import best_data_bit_event
from succinct_signed_packets_for_circuit_acceptance import block_weights


def masked_values(width):
    for mask in range(1 << width):
        for value in range(1 << width):
            if value & ~mask == 0:
                yield mask, value


def local_prices(weights):
    odds = [Fraction(weights[z ^ 1], weights[z]) for z in range(8)]
    denominator = lcm(*(x.denominator for x in odds))
    masses = [int(x * denominator) for x in odds]
    total = sum(masses)
    prices = {}
    for mask, value in masked_values(3):
        matches = [masses[z] for z in range(8) if z & mask == value]
        prices[mask, value] = Fraction(total * len(matches), 8 * sum(matches))
    return masses, prices


def budget_prices(local, max_reads, max_copies):
    """Add one independently available triple at a time, allowing unused reads."""
    unit = [max(g for (mask, _), g in local.items() if mask.bit_count() == k)
            for k in range(4)]
    table = [[Fraction(1)] * (max_reads + 1)]
    for _ in range(max_copies):
        previous = table[-1]
        table.append([max(unit[k] * previous[b - k] for k in range(min(3, b) + 1))
                      for b in range(max_reads + 1)])
    return unit, table


def check_compiler(weights, local, table, stats):
    for j, row in enumerate(table):
        for b, expected in enumerate(row):
            gain, witness = best_data_bit_event(weights, b, j)
            assert len(witness) <= j and sum(mask.bit_count() for mask, _ in witness) <= b
            assert gain == expected == prod(local[atom] for atom in witness)
            stats['finite copy and bit budgets with compiled witnesses'] += 1
    for b in range(len(table)):
        gain, witness = best_data_bit_event(weights, b)
        assert gain == table[b][b] == prod(local[atom] for atom in witness)
        stats['unlimited copy budgets with compiled witnesses'] += 1


def check_two_copies(masses, local, table, stats):
    # The independent check scores complete words before reading any bits.
    full = [masses[z & 7] * masses[z >> 3] for z in range(64)]
    total = sum(full)
    assert total == sum(masses) ** 2
    best_by_size = [Fraction(0)] * 7
    cylinders = {}
    for mask, value in masked_values(6):
        words = [z for z in range(64) if z & mask == value]
        count, mass = len(words), sum(full[z] for z in words)
        cylinders[mask, value] = count, mass
        gain = Fraction(count * total, 64 * mass)
        assert gain == local[mask & 7, value & 7] * local[mask >> 3, value >> 3]
        k = mask.bit_count()
        best_by_size[k] = max(best_by_size[k], gain)
        stats['two-copy transcript cylinders scored on complete words'] += 1
    assert [max(best_by_size[:k + 1]) for k in range(7)] == table[2][:7]

    # Every root choice and every pair of second choices, including stopping
    # or querying the same bit again. Test every nonempty union of real leaves.
    bound = table[2][2]
    attained = False
    for root in range(6):
        for children in product(range(-1, 6), repeat=2):
            leaves = {}
            for z, mass in enumerate(full):
                first = (z >> root) & 1
                child = children[first]
                mask = 1 << root
                if child >= 0:
                    mask |= 1 << child
                key = mask, z & mask
                count, weight = leaves.get(key, (0, 0))
                leaves[key] = count + 1, weight + mass
            assert all(cylinders[key] == pair for key, pair in leaves.items())
            leaves = list(leaves.values())
            for selected in range(1, 1 << len(leaves)):
                take = [leaf for i, leaf in enumerate(leaves) if selected >> i & 1]
                numerator = sum(count for count, _ in take) * total * bound.denominator
                ceiling = sum(weight for _, weight in take) * 64 * bound.numerator
                assert numerator <= ceiling
                attained |= numerator == ceiling
                stats['nonempty adaptive acceptance events'] += 1
            stats['adaptive trees including stops and repeated queries'] += 1
    assert attained


def main():
    cold = Fraction(1, 1 << 256)
    laws = {mode: block_weights(mode, cold) for mode in ('raw', 'bare', 'decorated')}
    # These reciprocal controls carry all information in a pair or a triple:
    # buying fresh single bits indefinitely has exactly zero advantage.
    for width in (2, 3):
        mask = (1 << width) - 1
        laws[width] = [Fraction(4 ** ((z & mask).bit_count() % 2)) for z in range(8)]
    laws['flat'] = [Fraction(1)] * 8

    stats = Counter()
    for mode, weights in laws.items():
        masses, local = local_prices(weights)
        unit, table = budget_prices(local, max_reads=9, max_copies=6)
        stats['single-copy masked assignments'] += len(local)
        if mode in ('raw', 'bare', 'decorated'):
            assert unit[1] == local[1, 1] > 1
            assert all(price < unit[1] for (mask, value), price in local.items()
                       if mask.bit_count() == 1 and (mask, value) != (1, 1))
            assert unit[2] < unit[1] ** 2 and unit[3] < unit[1] ** 3
            for b in range(len(table)):
                assert table[b][b] == local[1, 1] ** b
        elif mode in (2, 3):
            assert unit[:mode] == [1] * mode and unit[mode] > 1
            assert table[3][mode * 3] == unit[mode] ** 3
        else:
            assert unit == [1] * 4
        check_compiler(weights, local, table, stats)
        check_two_copies(masses, local, table, stats)
    for label, count in stats.items():
        print(count, label)


if __name__ == '__main__':
    main()
