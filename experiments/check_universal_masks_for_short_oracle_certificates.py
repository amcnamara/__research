"""Independently test short-pattern panels, cofactored ranges and actual classically read inputs."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from certificates_for_robust_total_oracle_machines import simulate
from check_monotone_decisions_from_succinct_interval_masks import from_mask, read_word
from check_two_oracle_worlds_for_native_estimation import native_images
from universal_masks_for_short_oracle_certificates import UniversalMasks, find_change


@cache
def printed_masks(bits, width):
    family = UniversalMasks(bits, width)
    sites = range(1 << bits)
    return tuple(sorted({sum(family.value(seed, x) << x for x in sites)
                         for seed in family.seeds()}))


def pattern_checks(stats):
    for bits, width in ((2, 1), (2, 2), (3, 2), (3, 3)):
        masks = printed_masks(bits, width)
        for sites in combinations(range(1 << bits), width):
            actual = {tuple((word >> x) & 1 for x in sites) for word in masks}
            assert actual == set(product((0, 1), repeat=width))
            stats["finite simultaneous patterns"] += len(actual)

    rng = Random(5802)
    for bits, width in ((37, 3), (193, 4), (521, 4), (1025, 3)):
        family = UniversalMasks(bits, width)
        degree = family.bucket_degree
        assert 1 << degree > (width * (width - 1) // 2) * ((bits - 1) // degree)
        for _ in range(15):
            sites = set()
            while len(sites) < width:
                sites.add(rng.getrandbits(bits))
            for values in product((0, 1), repeat=width):
                pattern = dict(zip(sorted(sites), values))
                seed = family.realizing_seed(pattern)
                assert all(family.value(seed, x) == bit for x, bit in pattern.items())
                stats["specified long-address patterns realized by a seed"] += 1


def certificate_width(size, f):
    worst = 0
    xs = range(1 << size)
    for x in xs:
        best = min(fixed.bit_count() for fixed in xs
                   if all(f(y) == f(x) for y in xs if not ((x ^ y) & fixed)))
        worst = max(worst, best)
    return worst


def dense_decisions(stats):
    size = 3
    words = range(1 << size)
    points = [frozenset(i for i in range(size) if x >> i & 1) for x in words]
    for table in range(256):
        f = from_mask(table)
        width = certificate_width(size, f)
        if width == 0:
            continue
        raw = {mask & 7 for mask in printed_masks(2, width)}
        panels = [sorted(raw)]
        if width <= 2:
            # A genuinely incomplete panel that still realizes every pattern on a pair.
            panels.append([0, 3, 5, 6])
        for panel_words in panels:
            panel = [from_mask(word) for word in panel_words]
            for fixed in product((-1, 0, 1), repeat=size):
                keep = sum((b >= 0) << j for j, b in enumerate(fixed))
                ones = sum((b == 1) << j for j, b in enumerate(fixed))
                expected = {f(x) for x in words if x & keep == ones}
                measured = {f(ones | (x & ~keep)) for x in panel_words}
                assert measured == expected
                stats["full subcube ranges recovered by a panel"] += 1

            def evaluate(mask):
                return f(read_word(size, mask))

            @cache
            def change(reference, forbidden):
                found = find_change(size, reference, forbidden, evaluate, panel)
                if found is not None:
                    assert found.isdisjoint(forbidden) and len(found) <= width
                    assert evaluate((reference ^ found).__contains__) != evaluate(reference.__contains__)
                    assert all(evaluate((reference ^ s).__contains__) == evaluate(reference.__contains__)
                               for s in points if s < found)
                    stats["panel-located minimal sensitive blocks"] += 1
                return found

            for word, positive in enumerate(points):
                val, trace, _ = simulate(lambda x: evaluate(x.__contains__), change,
                                         positive.__contains__)
                assert val == f(word) and len(trace) <= width**2 * (width+1)
                assert all(f(y) == val for y in words
                           if all(bool(y >> i & 1) == b for i, b in trace))
                stats["dense decisions without sign data"] += 1


def missing_points(stats):
    dim = 3
    n = 1 << dim
    samples = []
    for menu in range(1 << n):
        missing = [word for word in range(n) if not (menu >> word & 1)]
        for word in range(n):
            reachable = any(x == word and menu >> x & 1 for x in range(n))
            assert reachable == (word not in missing)
            stats["oblivious panel versus exact point indicators"] += 1
        assert bool(missing) == (menu != (1 << n) - 1)
        if menu in (0, 85, 127, 255):
            first = missing[0] if missing else 0
            for x in range(n):
                samples.append((2, 15 if x == first else 0))
    native_images(samples, stats)


def main():
    stats = Counter()
    pattern_checks(stats)
    dense_decisions(stats)
    missing_points(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
