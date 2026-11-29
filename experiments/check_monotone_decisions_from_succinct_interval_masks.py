"""Audit oriented certificates, unknown sign menus, dense masks, and SAT polarity controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_two_oracle_worlds_for_native_estimation import native_images
from monotone_decisions_from_succinct_interval_masks import (
    endpoint_values, simulate, simulate_with_sign_menu,
)


def from_mask(word):
    return lambda i: bool(word >> i & 1)


def read_word(size, mask):
    return sum(int(bool(mask(i))) << i for i in range(size))


def monotone_tables(size):
    for table in range(1 << (1 << size)):
        if all(not ((table >> x) & 1) or (table >> (x | (1 << j))) & 1
               for x in range(1 << size) for j in range(size)):
            yield table


def finite_certs(stats):
    size = 4
    for index, table in enumerate(monotone_tables(size)):
        value = from_mask(table)
        limits = {False: 0, True: 0}
        for x in range(1 << size):
            bit = value(x)
            critical = sum(value(x ^ (1 << i)) != bit for i in range(size))
            limits[bit] = max(limits[bit], critical)
        for true in range(1 << size):
            probes = []
            def decide(mask):
                stats["succinct monotone reference evaluations"] += 1
                return value(read_word(size, mask))
            def actual(i):
                assert i not in probes
                probes.append(i)
                return bool(true >> i & 1)
            answer, cert, rounds = simulate(size, decide, actual)
            assert answer == value(true)
            assert len(probes) <= limits[True] * (1 + limits[False])
            assert rounds <= 1 + limits[False]
            assert len(cert) <= limits[answer] and set(cert) <= set(probes)
            assert all(value(y) == answer for y in range(1 << size)
                       if all(bool((y >> j) & 1) == answer for j in cert))
            stats["actual unknown words and directional certificates"] += 1
        if index % 13:
            continue
        for chart in (3, 6, 9, 12):
            panel = [from_mask(bits) for bits in (0, 15, 5, 10, chart, 15 ^ chart)]
            def chart_value(mask):
                return value(read_word(size, mask) ^ chart)
            for restriction in product((-1, 0, 1), repeat=size):
                fixed = {i: bool(bit) for i, bit in enumerate(restriction) if bit >= 0}
                found = endpoint_values(chart_value, panel, fixed)
                full = {value(y ^ chart) for y in range(16)
                        if all(bool(y >> j & 1) == bit for j, bit in fixed.items())}
                assert set(found) == full
                stats["unknown-chart restriction ranges"] += 1
            for true in range(16):
                probes = []
                def actual(i):
                    assert i not in probes
                    probes.append(i)
                    return bool(true >> i & 1)
                answer, cert = simulate_with_sign_menu(size, chart_value, panel, actual)
                assert answer == value(true ^ chart)
                assert len(probes) <= limits[True] * (1 + limits[False])
                assert len(cert) <= limits[answer]
                assert all(value(y ^ chart) == answer for y in range(16)
                           if all(bool(y >> j & 1) == bit for j, bit in cert))
                stats["list-of-orientations certificates"] += 1


def large_addresses(stats):
    rng = Random(891)
    for bits in (33, 137, 521):
        size = 1 << bits
        points = [rng.randrange(size) for _ in range(13)]
        assert len(set(points)) == len(points)
        terms = [points[:3], points[3:7], points[7:10], points[10:]]
        def decide(mask):
            stats["large implicit masks evaluated"] += 1
            return any(all(mask(x) for x in term) for term in terms)
        for _ in range(12):
            measured = {x for x in points if rng.randrange(4) != 0}
            probes = []
            def actual(x):
                probes.append(x)
                return x in measured
            answer, cert, _ = simulate(size, decide, actual)
            assert answer == any(set(term) <= measured for term in terms)
            assert len(set(probes)) == len(probes) <= 13
            assert all(x in points for x in cert)
            stats["large-address true-bit reads"] += len(probes)


def grover_and_native(stats):
    samples = []
    vals = []
    for word in range(16):
        bits = [bool(word >> j & 1) for j in range(4)]
        signs = [1 - 2 * int(x) for x in bits]
        state = [F(sum(signs), 4) - F(sign, 2) for sign in signs]
        inversion = sum(a*a for a, bit in zip(state, bits) if bit)
        assert sum(a*a for a in state) == 1
        p = (inversion + F(sum(bits), 4)) / 2
        amplified = 1 - (1-p)**3
        assert (amplified == 0 and not any(bits)) or (amplified >= F(2, 3) and any(bits))
        vals.append(amplified)
        def decide(mask):
            return any(mask(j) for j in range(4))
        answer, cert, _ = simulate(4, decide, bits.__getitem__)
        assert answer == bool(amplified) and all(bits[j] == answer for j in cert)
        samples.append((2, 15 if answer else 0))
        stats["full-cube coherent OR probabilities"] += 1
    assert vals[1] > vals[3] > vals[7] > F(2, 3)
    native_images(samples, stats)


def legal_and_polarity(stats):
    rng = Random(38)
    for m in (2, 3, 4):
        assignments = list(product((0, 1), repeat=m))
        allowed = [sum(1 << (2*j + bit) for j, bit in enumerate(word)) for word in assignments]
        for trial in range(40):
            witnesses = {allowed[i] for i in range(len(allowed)) if rng.randrange(7) == 0}
            if trial < len(allowed):
                witnesses = {allowed[trial]}
            if trial == 39:
                witnesses = set()
            chain_changes = {0: 0}
            for table in range(1 << (2*m)):
                conflicting = any(table >> (2*j) & 3 == 3 for j in range(m))
                proper = table in witnesses
                conservative = any(w & table == w for w in witnesses)
                liberal = conflicting or proper
                if not conflicting:
                    assert proper == conservative == liberal
                assert not conservative or liberal
                if table:
                    predecessors = [table ^ (1 << j) for j in range(2*m) if table >> j & 1]
                    chain_changes[table] = max(
                        chain_changes[t] + int((t in witnesses) != proper) for t in predecessors)
                if witnesses and len(witnesses) == 1:
                    ideal = next(iter(witnesses))
                    # A point function is increasing after flipping the zero coordinates of its point.
                    chart = ((1 << (2*m)) - 1) ^ ideal
                    for j in range(2*m):
                        oriented = table ^ chart
                        upper = (oriented | (1 << j)) ^ chart
                        assert not proper or upper in witnesses
                    stats["unknown-polarity point-function words"] += 1
                stats["legal and conflicting dual-rail completions"] += 1
            assert conservative == bool(witnesses) and liberal
            assert chain_changes[table] == (2 if witnesses else 0)
            stats["exact full-chain alternation maxima"] += 1

    for m in range(1, 4):
        for r in range(1, m + 2):
            for count in range(1, (1 << m) + 1):
                mean = F(count, 1 << r)
                if not F(1, 4) <= mean <= F(1, 2):
                    continue
                found = all_hashes = 0
                for rows in product(range(1 << m), repeat=r):
                    buckets = Counter(sum(((x & row).bit_count() % 2) << j
                                          for j, row in enumerate(rows)) for x in range(count))
                    found += sum(t == 1 for t in buckets.values())
                    all_hashes += 1 << r
                assert F(found, all_hashes) >= mean - mean * mean >= F(3, 16)
                stats["finite unique-witness isolation thresholds"] += 1


def main():
    stats = Counter()
    finite_certs(stats)
    large_addresses(stats)
    grover_and_native(stats)
    legal_and_polarity(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
