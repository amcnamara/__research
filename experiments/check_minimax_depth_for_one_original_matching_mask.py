"""Compare transcript leaves with every possible mask on small original matrices."""

from functools import cache
from itertools import permutations
from math import comb, factorial
from random import Random

from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges, triangular_missing
from selecting_one_permission_mask_from_original_matching_entries import ferrers_mask, select_mask


def exact_depths(n):
    total = 1 << (n*n)
    full = total - 1
    perms = set(map(permutation_edges, permutations(range(n))))
    matchable = tuple(any(p & z == p for p in perms) for z in range(total))
    coefficient = sum((-1)**(n*n - z.bit_count()) for z in range(total) if matchable[z])
    assert abs(coefficient) == 1
    answers = [(1 << total) - 1] * total
    for z in range(total):
        if matchable[z]:
            answers[z] = sum(1 << mask for mask in range(total) if z & mask in perms)
    all_masks = (1 << total) - 1
    all_perms = sum(1 << p for p in perms)
    results = {}
    for name, family in (
        ("all", {z for z in range(total) if matchable[z]}),
        ("permutation", perms),
        ("one_extra", {z for z in range(total) if matchable[z] and z.bit_count() <= n+1}),
        ("ordered_ferrers", {triangular_missing(pi) for pi in permutations(range(n))}),
    ):
        @cache
        def leaves(lower, upper):
            if lower == upper:
                if lower not in family:
                    return all_masks, all_perms
                choices = answers[lower]
                return choices, choices & all_perms
            bit = (upper ^ lower) & -(upper ^ lower)
            mask0, named0 = leaves(lower, upper ^ bit)
            mask1, named1 = leaves(lower | bit, upper)
            return mask0 & mask1, named0 & named1

        @cache
        def depths(lower, upper):
            masks, named = leaves(lower, upper)
            possible = [p for p in perms if p & upper == p]
            if name == "all":
                essential = full
                for p in possible:
                    essential &= p
                acquired = any(p & ~(lower | essential) == 0 for p in perms)
                assert (not possible or acquired) == bool(masks) == bool(named)
                if possible:
                    # Each retained arbitrary mask restricts to its named matching on U.
                    remaining = masks
                    while remaining:
                        entry = remaining & -remaining
                        choice = entry.bit_length() - 1
                        assert named & (1 << (choice & upper))
                        remaining ^= entry
            if masks and named:
                return 0, 0
            children = []
            unknown = lower ^ upper
            while unknown:
                cell = unknown & -unknown
                zero = depths(lower, upper ^ cell)
                one = depths(lower | cell, upper)
                children.append(tuple(1 + max(i, j) for i, j in zip(zero, one)))
                unknown ^= cell
            return (0 if masks else min(a for a, _ in children),
                    0 if named else min(b for _, b in children))

        minimax = depths(0, full)
        # Pay for testing the criterion even at transcripts at which an optimum already stops.
        for upper in range(total):
            lower = upper
            while True:
                depths(lower, upper)
                if not lower:
                    break
                lower = (lower - 1) & upper
        results[name] = minimax
        leaves.cache_clear()
        depths.cache_clear()
    assert results["permutation"] == (0, comb(n, 2))
    assert n*n-n <= results["all"][0] <= n*n-1
    assert results["all"][0] == results["all"][1]
    print("Side, feasible matrices, full coefficient, partial transcripts, mask/named depths",
          n, sum(matchable), coefficient, 3**(n*n), results)
    return results


def execution(n, z, selector):
    seen = set()

    def read(i, j):
        address = i * n + j
        assert address not in seen
        seen.add(address)
        return bool(z & (1 << address))

    mask = selector(n, read)
    return mask, len(seen)


def test_readers():
    rng = Random(943777)
    for n in (2, 3, 4, 6, 13):
        all_small = n <= 3
        if all_small:
            permutations_tested = list(permutations(range(n)))
            matrices = list(range(1 << (n*n)))
        else:
            permutations_tested = [rng.sample(range(n), n) for _ in range(120)]
            matrices = [rng.getrandbits(n*n) for _ in range(120)]
        ferrers_max = general_max = 0
        for pi in permutations_tested:
            z = triangular_missing(pi)
            p, price = execution(n, z, ferrers_mask)
            assert p == permutation_edges(pi)
            assert price <= sum((i-1).bit_length() for i in range(1, n+1))
            ferrers_max = max(ferrers_max, price)
            matrices.append(z)
        for z in matrices:
            mask, price = execution(n, z, select_mask)
            meets = mask != 0 and mask & z == mask
            if n <= 6:
                assert meets == any(z & p == p for pi in permutations(range(n))
                                    for p in (permutation_edges(pi),))
            else:
                if mask and not meets:
                    # Validate deficiency independently by the Hall subset criterion.
                    rows = [(z >> (n*i)) & ((1 << n)-1) for i in range(n)]
                    unions = [0]
                    for row in rows:
                        unions += [value | row for value in unions]
                    assert any(site.bit_count() > neighbors.bit_count()
                               for site, neighbors in enumerate(unions))
            assert price <= n*n - 1
            if mask:
                assert mask.bit_count() == n
                assert all(((mask >> (n*i)) & ((1 << n)-1)).bit_count() == 1 for i in range(n))
                assert all(sum((mask >> (n*i+j)) & 1 for i in range(n)) == 1 for j in range(n))
            general_max = max(general_max, price)
        print("Side, arbitrary-graph trials, Ferrers trials, maximum observed reads, Ferrers information floor",
              n, len(matrices), len(permutations_tested), general_max, ferrers_max,
              (factorial(n)-1).bit_length())


if __name__ == "__main__":
    assert exact_depths(2)["all"] == (2, 2)
    assert exact_depths(3)["all"] == (6, 6)
    test_readers()
