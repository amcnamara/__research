"""Literal minimum and full-lift controls for the sparse permutation checks."""

from collections import Counter
from itertools import permutations
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_sparse_transversal_controls import adjacent_checks, line_masks, permutation_masks
from transversal_violations_as_ternary_source_loss import TransversalSource


def check_local():
    atoms = 0
    for r in (2, 3):
        source = TransversalSource(r, (tuple(range(r)),))
        masks = literal_masks(source.rows)
        for pattern in range(1 << r):
            cells = sum(((pattern >> i) & 1) << (r * i + i) for i in range(r))
            histogram = Counter(loss(masks, cells | (z << (r * r)))
                                for z in range(1 << (3 + 3 * r)))
            accepted = pattern.bit_count() == 1
            assert min(histogram) == int(not accepted)
            assert histogram[0] == int(accepted)
            assert loss(masks, source.complete(cells)) == min(histogram)
            atoms += sum(histogram.values())
    return atoms


def check_named():
    rng = Random(734)
    full_rows = source_rows = 0
    for r in (3, 4, 5):
        random_checks = rng.sample(list(permutations(range(r))), r + 1)
        rows, columns = line_masks(r)
        for checks in (adjacent_checks(r), random_checks):
            source = TransversalSource(r, checks)
            trans = permutation_masks(r, checks)
            masks = literal_masks(source.rows)
            assert all(len(set(map(abs, row))) == 3 for row in source.rows)
            assert len(source.rows) == (12 * r + 9) * len(trans)
            assert source.name_count == r * r + (3 * r + 3) * len(trans)
            occurrences = Counter(abs(bit) for row in source.rows for bit in row)
            assert max(count for name, count in occurrences.items() if name > r * r) <= 17
            for name in range(1, r * r + 1):
                assert occurrences[name] == 8 * sum(name in scope for scope in source.scopes)
            matrices = rows + columns + [0, (1 << (r * r)) - 1]
            matrices.extend(rng.getrandbits(r * r) for _ in range(9))
            for cells in matrices:
                failures = sum((cells & mask).bit_count() != 1 for mask in trans)
                assert loss(masks, source.complete(cells)) == failures
                source_rows += len(masks)
            for cells in (rows[0], rng.getrandbits(r * r)):
                for decorated in (False, True):
                    full_rows += realize_source_word(source.rows, source.complete(cells), decorated)
    return source_rows, full_rows


if __name__ == "__main__":
    print("fixed-matrix auxiliary completions:", check_local(), flush=True)
    print("named ternary and original lifted rows:", check_named())
