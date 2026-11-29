"""Compare the public implication search to all full words and optimal decision trees."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

from searching_two_read_witnesses import TwoReadSearch


def accepted_masks(paths, size):
    return tuple(
        sum(1 << name for name in {
            name for name, path in paths
            if all(bool(word >> (abs(lit) - 1) & 1) == (lit > 0) for lit in path)
        })
        for word in range(1 << size)
    )


def optimal_depth(outputs, size):
    """Independent minimization over all returned names and every next address."""
    @lru_cache(None)
    def solve(free, base):
        if not free:
            return outputs[base], 0
        first = free & -free
        common = solve(free ^ first, base)[0] & solve(free ^ first, base | first)[0]
        if common:
            return common, 0
        depth = free.bit_count()
        options = free
        while options:
            bit = options & -options
            options ^= bit
            child = free ^ bit
            depth = min(depth, 1 + max(solve(child, base)[1], solve(child, base | bit)[1]))
        return 0, depth

    return solve((1 << size) - 1, 0)[1]


def exercise(paths, size, stats):
    masks = accepted_masks(paths, size)
    if 0 in masks:
        try:
            TwoReadSearch(paths)
        except ValueError:
            stats["incomplete covers rejected"] += 1
            return
        raise AssertionError("Non-total cover accepted")
    engine = TwoReadSearch(paths)
    cap = max(mask.bit_count() for mask in masks)
    worst = 0
    for word, mask in enumerate(masks):
        observed = set()

        def read(variable):
            assert variable not in observed
            observed.add(variable)
            return word >> (variable - 1) & 1

        assert mask >> engine.solve(read) & 1
        worst = max(worst, len(observed))
        stats["actual words returning a valid name"] += 1
    optimum = optimal_depth(masks, size)
    assert optimum <= worst <= 1 + (8 * cap - 1).bit_length()
    stats["optimal all-name decision depths"] += 1
    return optimum, cap, worst


def main():
    stats = Counter()
    unary_binary = [(i,) for i in (-2, -1, 1, 2)] + list(product((-1, 1), (-2, 2)))
    for take in product((False, True), repeat=len(unary_binary)):
        paths = [(i, path) for i, (path, chosen) in enumerate(zip(unary_binary, take)) if chosen]
        exercise(paths, 2, stats)

    rng = Random(80573)
    literals = tuple(j for i in range(1, 6) for j in (i, -i))
    pairs = tuple(pair for pair in combinations(literals, 2) if pair[0] != -pair[1])
    for trial in range(256):
        paths = list(enumerate(rng.sample(pairs, rng.randint(4, 20))))
        # Both disjoint accepting leaves have the same name. Some repeat an address.
        selector, left, right = rng.sample(range(1, 6), 3)
        paths.extend([(22, (selector, left, left)), (22, (-selector, right))])
        if trial % 4 == 0:
            paths.append((23, (-left,)))
            paths.append((24, (-right,)))
        exercise(paths, 5, stats)
    assert exercise([(0, (1,)), (0, (-1,))], 1, stats)[0] == 0
    assert exercise([(0, ())], 0, stats) == (0, 1, 0)

    for length in range(2, 13):
        paths = [(0, (-1,)), (length - 1, (length - 1,))]
        paths.extend((i, (i, -(i + 1))) for i in range(1, length - 1))
        masks = accepted_masks(paths, length - 1)
        assert max(mask.bit_count() for mask in masks) == (length + 1) // 2
        assert {mask for mask in masks if mask.bit_count() == 1} == {1 << i for i in range(length)}
        depth = optimal_depth(masks, length - 1)
        assert depth == (length - 1).bit_length()
        for word, mask in enumerate(masks):
            low, high = 0, length
            reads = 0
            while high - low > 1:
                middle = (low + high) // 2
                if word >> (middle - 1) & 1:
                    low = middle
                else:
                    high = middle
                reads += 1
            assert mask >> low & 1 and reads <= depth
            stats["chain words at the sharp optimal cap"] += 1
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
