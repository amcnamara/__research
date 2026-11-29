"""Exhaust the connected component sizes of fixed comparisons on a 15+15 pivot."""
from collections import Counter

BANK = 15


def component_lists(edges):
    """Enumerate bipartite forests up to their mixed component size pairs."""
    types = sorted(
        (a + b - 1, a, b)
        for a in range(1, BANK + 1)
        for b in range(1, BANK + 1)
    )

    def visit(start, left, right, remaining, chosen):
        if remaining == 0:
            yield chosen
            return
        for i in range(start, len(types)):
            cost, a, b = types[i]
            if cost > remaining:
                break
            if a <= left and b <= right:
                yield from visit(i, left - a, right - b, remaining - cost,
                                 chosen + ((a, b),))

    yield from visit(0, BANK, BANK, edges, ())


def permits_equal_pairs(components, target):
    """Can both banks have at least target equal exterior literal pairs?"""
    capacity = BANK - target
    free_positive = BANK - sum(a for a, _ in components)
    best = [free_positive] * (capacity + 1)
    for a, b in components:
        for j in range(capacity, b - 1, -1):
            best[j] = max(best[j], a + best[j - b])
    return best[capacity] >= target


def reachable_pairs(components):
    """Independent subset calculation. Bit (16*b+a) denotes a selected (a,b)."""
    reachable = 1
    for a, b in components:
        reachable |= reachable << (16 * b + a)
    return reachable


def literal_losses(positive_pairs, negative_pairs):
    """Sum failed ternary OR rows for each pivot bit and each global flip."""
    def at(pivot, flip):
        return sum(
            not ((pivot ^ neg) or (x ^ flip) or (y ^ flip))
            for neg, bank in enumerate((positive_pairs, negative_pairs))
            for x, y in bank
        )
    return [min(at(0, flip), at(1, flip)) for flip in (0, 1)]


def main():
    expected = {18: (23593, 0), 19: (32284, 1)}
    for edges in (18, 19):
        tally = Counter()
        examples = []
        for parts in component_lists(edges):
            permits_six = permits_equal_pairs(parts, 6)
            free_positive = BANK - sum(a for a, _ in parts)
            mask = sum(1 << (16 * b + a) for b in range(10)
                       for a in range(max(0, 6 - free_positive), 16))
            assert permits_six == bool(reachable_pairs(parts) & mask)
            tally[permits_six] += 1
            if not permits_six and len(examples) < 3:
                examples.append(parts)
        print(edges, 'forest profiles admitting 6 per bank', tally[True],
              'excluding 6', tally[False], 'first winning profiles', examples)
        assert (tally[True], tally[False]) == expected[edges]
        if edges == 19:
            assert examples == [((10, 10),)]
    assert not permits_equal_pairs(((10, 10),), 6)
    assert permits_equal_pairs(((10, 10),), 5)
    # At least six equal pairs per bank allow three 00 and three 11 in each.
    witness = [(0, 0)] * 3 + [(1, 1)] * 3 + [(0, 1)] * 9
    assert literal_losses(witness, witness) == [3, 3]
    # An alternating path on the first ten slots of either bank has 19 edges.
    # Flip exchanges 00 and 11. On 15 clean stars the first ten positive
    # pairs are unequal and every negative pair is equal. The 16th is dirty.
    totals = [0, 0]
    dirty = 0
    for star in range(16):
        positive_equal = 15 if star == 15 else 5
        false_pairs = 2 if star < 8 else (3 if star < 15 else 8)
        def bank(equals):
            return ([(0, 1)] * (15 - equals) + [(0, 0)] * false_pairs
                    + [(1, 1)] * (equals - false_pairs))
        positive, negative = bank(positive_equal), bank(15)
        requests = []
        for i in range(10):
            a, b = positive[i]
            c, d = negative[i]
            requests.extend((1 ^ a ^ b, c ^ d))
        dirty += len(set(requests)) > 1
        costs = literal_losses(positive, negative)
        totals = [total + cost for total, cost in zip(totals, costs)]
    assert dirty == 1 and totals == [45, 45]
    print('dirty stars', dirty, 'of 16. Two original losses', totals, 'on 480 rows')


if __name__ == '__main__':
    main()
