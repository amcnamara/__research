"""Exhaust finite Simon completions, adaptive transcript odds and literal checks."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, perm

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from verifying_hidden_periods_on_every_table import (
    axes, bit_checks, collision_name, coset_representatives, possible_periods, verified)
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def exact_tables(size):
    tables = {}
    for period in range(1, size):
        reps = coset_representatives(size, period)
        for values in permutations(range(size // 2)):
            by_rep = dict(zip(reps, values))
            table = tuple(by_rep[min(x, x ^ period)] for x in range(size))
            assert table not in tables
            tables[table] = period
    return tables


def completions(tables, stats):
    size, alphabet = 8, 4
    for k in range(alphabet + 1):
        for sites in combinations(range(size), k):
            literal = defaultdict(Counter)
            for table, period in tables.items():
                observed = tuple(table[x] for x in sites)
                literal[observed][period] += 1
            periods = possible_periods(size, sites)
            for observed in permutations(range(alphabet), k):
                counts = literal[observed]
                assert counts == {s: factorial(alphabet - k) for s in periods}
                stats["complete distinct-valued transcripts"] += 1
                # Direct mass under every possible class of incompatible periods.
                for mask in range(1, 1 << (size - 1)):
                    bad = [s for s in range(1, size) if mask >> (s - 1) & 1]
                    hits = sum(counts[s] for s in bad)
                    denom = len(bad) * factorial(alphabet)
                    lower = max(0, len(bad) - comb(k, 2))
                    assert hits * len(bad) * perm(alphabet, k) >= denom * lower
                    if 2 * comb(k, 2) <= len(bad):
                        assert 2 * hits * alphabet**k >= denom
                    stats["incompatible-class cylinder bounds"] += 1
    for m in range(2, 17):
        sites = axes(m)
        split = m // 2
        assert len(sites) == (1 << split) + (1 << (m - split)) - 1
        # Exhibit the two axis sites for every nonzero difference without
        # enumerating quadratic products of an exponentially growing set.
        for x in range(1, 1 << m):
            low = x % (1 << split)
            assert low in sites and (x ^ low) in sites and x ^ low != low
            stats["axis differences"] += 1


def adaptive_event(table, guess, seed):
    """A verifier using measured values to choose later query addresses."""
    address = seed % 8
    observations = {}
    for step in range(2 + seed % 2):
        value = table[address]
        observations[address] = value
        if value == guess % 4 and step:
            break
        address = (3 * address + value + guess + step + 1) % 8
    return (len(set(observations.values())) == len(observations)
            and (sum(observations.values()) + address + seed) % 3 != 0)


def total_tables(tables, stats):
    exact_events = Counter()
    random_events = Counter()
    pairs = tuple(combinations(range(8), 2))
    for table in product(range(4), repeat=8):
        read = table.__getitem__
        names = set()
        for x, y in pairs:
            if read(x) == read(y):
                name = collision_name(read, x, y)
                assert verified(read, 8, name)
                names.add(name)
                stats["certified collisions"] += 1
        direct = {(s,) for s in range(1, 8) if read(0) == read(s)}
        direct.update((x, y) for x, y in pairs
                      if read(x) == read(y) and read(0) != read(x ^ y))
        assert direct == names and names
        if table in tables:
            assert names == {(tables[table],)}
        for guess, seed in product((1, 2, 5), range(4)):
            if adaptive_event(table, guess, seed):
                random_events[guess, seed] += 1
                if table in tables and tables[table] != guess:
                    exact_events[guess, seed] += 1
        stats["complete compressing tables"] += 1
    for key in product((1, 2, 5), range(4)):
        random_mass = Fraction(random_events[key], 4**8)
        exact_mass = Fraction(exact_events[key], 6 * factorial(4))
        assert random_mass > 0 and 2 * exact_mass >= random_mass
        stats["adaptive verifier mass comparisons"] += 1


def fourier_and_search(stats):
    for m in range(2, 6):
        size = 1 << m
        for s in range(1, size):
            reps = coset_representatives(size, s)
            for frequency in range(size):
                total = sum(((-1)**((a & frequency).bit_count())
                             + (-1)**(((a ^ s) & frequency).bit_count()))**2
                            for a in reps)
                assert total == (0 if (s & frequency).bit_count() % 2 else 2 * size)
                stats["exact Fourier measurement probabilities"] += 1
    # Independent finite checks of the sample-and-search argument at all
    # occupancy profiles with small compressing domain.
    def partitions(total, maximum):
        if total == 0:
            yield ()
        else:
            for first in range(1, min(total, maximum) + 1):
                for tail in partitions(total - first, first):
                    yield (first, *tail)

    for size in range(4, 15, 2):
        for profile in partitions(size, size):
            if len(profile) > size // 2:
                continue
            labels = tuple(i for i, n in enumerate(profile) for _ in range(n))
            nonsingle = {i for i, n in enumerate(profile) if n > 1}
            for k in range(1, min(5, size // 2) + 1):
                good = 0
                for sites in combinations(range(size), k):
                    inside = {labels[x] for x in sites}
                    if len(inside) < k:
                        good += 1
                    else:
                        marked = sum(profile[i] - 1 for i in inside)
                        assert marked >= len(inside & nonsingle)
                        good += 4 * marked >= k
                    stats["collision-search sample sets"] += 1
                assert 3 * good >= comb(size, k)


def native(stats):
    for width, fallback, decorated in product((1, 2, 3), (False, True), (False, True)):
        rows = bit_checks(width, fallback)
        _, _, blocks = print_native(rows, decorated)
        masks = literal_masks([row for block in blocks for row in block])
        for a, b, c, d in product(range(1 << width), range(1 << width), range(2), range(2)):
            word = a | (b << width) | (c << (2 * width)) | (d << (2 * width + 1))
            expected = (a ^ b).bit_count() + int(fallback and c == d)
            for anchor in (0, 1):
                full = lift_word(rows, word, decorated, anchor, False)
                assert loss(masks, full) == expected
                stats["literal verifier rows at the optimizing section"] += len(masks)


def main():
    stats = Counter()
    tables = exact_tables(8)
    assert len(tables) == 168
    completions(tables, stats)
    total_tables(tables, stats)
    fourier_and_search(stats)
    native(stats)
    for key, count in stats.items():
        print(f"{key}: {count:,}")


if __name__ == "__main__":
    main()
