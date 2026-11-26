"""Small checks of binary group-algebra units, flag bases, and site overrides."""
from itertools import product
from random import Random

from product_curve import mul


def xor_sum(values):
    result = 0
    for value in values:
        result ^= value
    return result


def convolution(left, right):
    return [
        xor_sum(mul(value, right[syndrome ^ index]) for index, value in enumerate(left))
        for syndrome in range(len(left))
    ]


def full_rank(rows):
    rows = [row[:] for row in rows]
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return False
        rows[i], rows[pivot] = rows[pivot], rows[i]
        for j in range(i + 1, len(rows)):
            a, b = rows[i][i], rows[j][i]
            rows[j] = [mul(a, x) ^ mul(b, y) for x, y in zip(rows[j], rows[i])]
    return True


def weighted_pairs(sites, target):
    result = 1
    for i, bit in enumerate(target):
        first, second = sites[2 * i : 2 * i + 2]
        factor = xor_sum(mul(first[x], second[bit ^ x]) for x in (0, 1))
        result = mul(result, factor)
    return result


def binary_span(columns):
    values = {0}
    for column in columns:
        values.update([x ^ column for x in values])
    return values


def linking_checks():
    # Enumerate every 2-by-5 column configuration and sample 3-by-7 ones.
    # For every equal-width interval, ask whether all separating subsets
    # maintain the width. If so, seek the actual pin-or-sum permutation.
    rng = Random(3193)
    configurations = list(product(range(4), repeat=5))
    configurations.extend(tuple(rng.randrange(8) for _ in range(7)) for _ in range(48))
    checks = 0
    positive_width = 0
    nontrivial_basis = 0
    for columns in configurations:
        end = (1 << len(columns)) - 1
        spans = [
            binary_span(x for j, x in enumerate(columns) if subset & (1 << j))
            for subset in range(end + 1)
        ]
        boundary = [spans[t] & spans[end ^ t] for t in range(end + 1)]
        for i in range(len(columns)):
            prefix = (1 << i) - 1
            for j in range(i + 1, len(columns) + 1):
                next_prefix = (1 << j) - 1
                left, right = boundary[prefix], boundary[next_prefix]
                if len(left) != len(right):
                    continue
                choices = [mask << i for mask in range(1 << (j - i))]
                if any(len(boundary[prefix | mask]) < len(left) for mask in choices):
                    continue
                for mask in choices:
                    free = spans[mask]
                    if len(free) != 1 << mask.bit_count():
                        continue
                    image = [[q for q in right if p ^ q in free] for p in left]
                    if all(len(row) == 1 for row in image) and len({row[0] for row in image}) == len(left):
                        break
                else:
                    raise AssertionError((columns, i, j, left, right))
                checks += 1
                positive_width += len(left) > 1
                nontrivial_basis += mask != 0
    return checks, positive_width, nontrivial_basis


def main():
    # Two rank increments. The second block's conditioned output may vary in
    # the first increment. The unconditioned final block mixes all syndromes.
    first = [[2, 0, 0, 0], [0, 7, 0, 0]]
    checked = 0
    for c, d in product(range(1, 6), repeat=2):
        if c == d:
            continue
        next_block = [[c, d, 0, 0], [0, 0, d, c]]
        for other in ([5, 5, 2, 3], [8, 2, 0, 0], [0, 0, 1, 0]):
            products = [convolution(convolution(x, y), other) for x, y in product(first, next_block)]
            assert full_rank(products)
            assert all(any(row[column] for row in products) for column in range(4))
            checked += 1

    # On paired bits require every pair to have odd parity. Give the two
    # sites in a pair identical generic weights. Any untouched pair cancels.
    k = 3
    for t in range(2, 64):
        for selected in product((False, True), repeat=k):
            sites = []
            for change in selected:
                sites.extend([(1, 0) if change else (1, t), (1, t)])
            assert bool(weighted_pairs(sites, [1] * k)) == all(selected)
    print(f'{checked} full-rank group-algebra bases; 62 field values times 8 pin patterns passed')
    linked, positive, nontrivial = linking_checks()
    print(f'{linked} linked intervals passed, {positive} with positive width, {nontrivial} needing a nonempty free basis')


if __name__ == '__main__':
    main()
