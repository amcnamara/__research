"""Compile literal guard sums and check the product certificate on complete native names."""

from collections import Counter
from itertools import permutations, product

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from zero_loss_moments_on_the_printed_five_row_source import literal_truth


def multiply(a, b):
    result = set()
    for left in a:
        for right in b:
            result.symmetric_difference_update((left | right,))
    return result


def falsity(row):
    result = {0}
    for lit in row:
        factor = {1 << (abs(lit)-1)}
        if lit > 0:
            factor.add(0)
        result = multiply(result, factor)
    return result


def combine(rows):
    result = set()
    for row in rows:
        result ^= falsity(row)
    return result


def evaluate(polynomial, word):
    return sum((word & mask) == mask for mask in polynomial) % 2


def guard_product(source, decorated):
    """Return the input clauses used at each inference and the derived quadratic."""
    anchor, count, blocks = print_native(source, decorated)
    step = 7 if decorated else 5
    factors = []
    path_names = []
    for clause, block in zip(source, blocks):
        left = anchor
        names = []
        for j, lit in enumerate(clause):
            premises = block[j*step:j*step+2]
            right = -premises[0][1]
            assert premises == [(left, -right, lit), (-left, right, lit)]
            target = multiply(falsity((lit,)), {1 << (left-1), 1 << (right-1)})
            assert combine(premises) == target
            factors.append((premises, target))
            names.append(right)
            left = right
        premises = block[-4:]
        target = {0, 1 << (anchor-1), 1 << (left-1)}
        assert combine(premises) == target
        factors.append((premises, target))
        path_names.append(names)
    return anchor, count, factors, path_names


def pointwise_identities():
    stats = Counter()
    for order in permutations((1, 2, 3)):
        for signs, decorated in product(product((-1, 1), repeat=3), (False, True)):
            row = tuple(l*s for l, s in zip(order, signs))
            _, _, factors, _ = guard_product([row], decorated)
            for premises, target in factors:
                support = sorted({abs(lit)-1 for clause in premises for lit in clause})
                masks = literal_masks(premises)
                for word in range(1 << len(support)):
                    full = sum((word >> i & 1) << j for i, j in enumerate(support))
                    value = evaluate(target, full)
                    assert value == loss(masks, full) % 2
                    assert value == bool(loss(masks, full))
                    stats["truth-table evaluations of printed premises"] += len(premises)
                assert all(mask.bit_count() <= 2 for mask in target)
                stats["integer-addressed guarded sums"] += 1
    return stats


def path_counts():
    all_corners = [tuple((j+1)*(-1 if w >> j & 1 else 1) for j in range(3))
                   for w in range(8)]
    sources = [all_corners, all_corners[1:],
               [(1, 2, 3), (-2, 4, 5), (3, -5, 6), (-4, -6, 1)]]
    stats = Counter()
    for source, decorated in product(sources, (False, True)):
        anchor, names, factors, paths = guard_product(source, decorated)
        raw = anchor-1
        source_masks = literal_masks(source)
        satisfiers = 0
        for x, a in product(range(1 << raw), range(2)):
            count = 1
            formula = 1
            pins = x | (a << raw)
            for i, row in enumerate(source):
                h = sum(literal_truth(x, lit) for lit in row)
                allowed = []
                for word in range(8):
                    full = pins | sum((word >> j & 1) << (site-1) for j, site in enumerate(paths[i]))
                    failures = [evaluate(target, full) for _, target in factors[4*i:4*i+4]]
                    prefix = 0
                    for failure in failures:
                        updated = 1 ^ ((1 ^ prefix)*(1 ^ failure))
                        assert prefix or failure or updated == 0
                        prefix = updated
                        stats["two-premise accumulator steps"] += 1
                    if prefix == 0:
                        allowed.append(word)
                expected = 1 << (h-1) if h else 0
                assert len(allowed) == expected
                count *= len(allowed)
                formula *= expected
            other = names-anchor-3*len(source)
            assert other == (10 if decorated else 7)*len(source)
            assert (count << other) == (formula << other)
            assert bool(count) == (loss(source_masks, x) == 0)
            satisfiers += bool(count)
            stats["exact core extension fibers"] += 1
        if source == all_corners:
            assert satisfiers == 0
        elif source == all_corners[1:]:
            assert satisfiers == 2
        else:
            assert satisfiers > 2
        stats["full positive comparator prints" if satisfiers else "full negative prints"] += 1
    return stats


def complete_single_block():
    stats = Counter()
    row = (2, -3, 1)
    for decorated in (False, True):
        anchor, names, factors, _ = guard_product([row], decorated)
        mask = literal_masks([c for pair, _ in factors for c in pair])
        counts = Counter()
        for full in range(1 << names):
            if loss(mask, full) == 0:
                counts[full & ((1 << anchor)-1)] += 1
            stats["full assignments to all helper names"] += 1
        for pins in range(1 << anchor):
            h = sum(literal_truth(pins, lit) for lit in row)
            expected = 1 << (h-1+names-anchor-3) if h else 0
            assert counts[pins] == expected
            stats["exhaustive extension counts"] += 1
    return stats


if __name__ == "__main__":
    print("Numbered quadratic and endpoint equations", pointwise_identities())
    print("Complete projected fibers and semantic proof steps", path_counts())
    print("All helpers free in the quadratic core", complete_single_block())
