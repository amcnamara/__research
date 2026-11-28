"""Check exact path kernels on all joint outcomes of the guarded square."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from contextual_plane_relaxation import BITS3, compiled_rows, square_contexts, trace


def verify_seed():
    tables = {}
    for left, right in product(range(2), repeat=2):
        passing = []
        for a, b, *leaves in product(range(2), repeat=5):
            path = (left, a, b, right)
            if all(not (v == w == leaf) for v, w, leaf in zip(path, path[1:], leaves)):
                passing.append((a, b, *leaves))
        expected = 14 if left != right else 13
        assert len(passing) == expected
        weights = Counter(passing[j % expected] for j in range(182))
        assert all(w == 182 // expected for w in weights.values())
        cuts = [0, 0, 0]
        for (a, b, *_), weight in weights.items():
            path = (left, a, b, right)
            for k, (v, w) in enumerate(zip(path, path[1:])):
                cuts[k] += weight * (v != w)
        rates = tuple(Fraction(bit, 182) for bit in cuts)
        assert rates == 3 * (Fraction(5, 7) if left != right else Fraction(8, 13),)
        tables[left, right] = rates[0]
    return tables


def verify_contexts(tables):
    contexts = square_contexts()
    comparisons = 0
    for old in BITS3:
        for _, parity, _, projectors in contexts:
            for forbidden in BITS3:
                if sum(forbidden) % 2 == parity:
                    continue
                for w, projector in zip(BITS3, projectors):
                    if not trace(projector):
                        continue
                    guard = tuple(i ^ j for i, j in zip(w, forbidden))
                    for row in compiled_rows((*old, *guard)):
                        assert sum(a != b for a, b in combinations(row, 2)) == 2
                        triangle = sum(tables[a, b] for a, b in combinations(row, 2))
                        # Six opposite-rail consistency edges per source clause.
                        assert (6 * tables[0, 1] + triangle) / 9 == Fraction(64, 91)
                        comparisons += 1
    return comparisons


if __name__ == '__main__':
    table = verify_seed()
    print(f'{len(table) * 182} seeded path extensions; '
          f'{verify_contexts(table)} guarded eigenrows at mean 64/91')
