"""Check which permissions can carry a count residue without changing a physical word count."""

from itertools import combinations, permutations

from check_random_scores_on_paired_permanent_prints import count_pinned
from matching_signed_exact_cover_components import reduced_print
from random_scores_on_paired_permanent_prints import fixed_panel_core, matrix_target


def permission_matrix(bits, side, modulus):
    """Repeat each old bit in unused positions of an upper triangular dummy block."""
    small = len(bits)
    if modulus < 1 or side < small:
        raise ValueError("invalid modulus or target dimension")
    slots = list(combinations(range(small, side), 2))
    if len(slots) < (modulus - 1) * small**2:
        raise ValueError("too few dummy permissions")
    matrix = [[int(i == j) for j in range(side)] for i in range(side)]
    available = iter(slots)
    for i, row in enumerate(bits):
        for j, bit in enumerate(row):
            matrix[i][j] = bit
            for _ in range(modulus - 1):
                a, b = next(available)
                matrix[a][b] = bit
    return matrix


def permanent_on_subsets(matrix):
    counts = {0: 1}
    for row in matrix:
        next_counts = {}
        for mask, count in counts.items():
            for col, bit in enumerate(row):
                if bit and not mask & (1 << col):
                    extended = mask | (1 << col)
                    next_counts[extended] = next_counts.get(extended, 0) + count
        counts = next_counts
    return counts.get((1 << len(matrix)) - 1, 0)


def check(small, side, modulus, physical):
    if physical:
        core, size, representatives = fixed_panel_core(side)
        model, mapping = reduced_print(core, range(1, size + 1))
    positives = 0
    for mask in range(1 << (small**2)):
        bits = [[(mask >> (i * small + j)) & 1 for j in range(small)] for i in range(small)]
        expanded = permission_matrix(bits, side, modulus)
        weight = sum(map(sum, expanded))
        assert weight == side - small + modulus * mask.bit_count()
        expected = sum(all(bits[i][j] for i, j in enumerate(order)) for order in permutations(range(small)))
        assert permanent_on_subsets(expanded) == expected
        positives += int(expected > 0)
        if physical:
            fixed = {0: 0}
            for site, (_, allow_one) in enumerate(matrix_target(expanded, size, representatives), 1):
                if not allow_one:
                    root, flip = mapping[site]
                    assert fixed.setdefault(root, flip) == flip
            assert count_pinned(core, fixed, model.rows, mapping) == expected
        # On a known layer the threshold on all the other permissions reads the opposite rail.
        assert all((weight - bit >= weight) == (not bit) for row in expanded for bit in row)
    return (1 << (small**2)), positives, size if physical else None


if __name__ == "__main__":
    for params in [(2, 6, 2, True), (3, 8, 2, False), (3, 10, 3, False), (3, 15, 8, False)]:
        print(params, check(*params))
