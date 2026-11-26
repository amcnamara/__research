"""Test minimal exterior relations and the low-rank test for missed affine fibers."""

from itertools import combinations
from random import Random

from quadratic_pair_dichotomy import rank


def xor_all(values):
    result = 0
    for value in values:
        result ^= value
    return result


def exterior(rows):
    terms = {0}
    for row in rows:
        following = set()
        for a in terms:
            for b in row:
                if not a & b:
                    following.symmetric_difference_update((a | b,))
        terms = following
    return terms


def matrix(row, p):
    return [xor_all(term ^ 1 << i for term in row if term >> i & 1) for i in range(p)]


def combinations_of(forms):
    result = [set()]
    for form in forms:
        result += [former ^ form for former in result]
    return result


def check_contractions(forms, p):
    k = len(forms)
    if exterior(forms):
        return 0
    complements = [exterior(forms[:i] + forms[i + 1:]) for i in range(k)]
    forms_by_mask = combinations_of(forms)
    row_matrices = [matrix(form, p) for form in forms]
    coefficient_rows = []
    for indices in combinations(range(p), 2 * (k - 1)):
        coords = sum(1 << i for i in indices)
        weights = sum(1 << j for j, terms in enumerate(complements) if coords in terms)
        coefficient_rows.append(weights)
        contracted = matrix(forms_by_mask[weights], p)
        probes = [row[i] for row in row_matrices for i in indices]
        # Kernel containment is equivalent to row-space containment.
        assert rank(probes + contracted) == rank(probes)
    if rank(coefficient_rows) == k:
        support_rows = [row for block in row_matrices for row in block]
        assert rank(support_rows) <= 2 * k * k * (k - 1)
    return len(coefficient_rows)


def check_missing(forms, p, rng):
    h = len(forms)
    all_forms = combinations_of(forms)
    perturbation = [rng.randrange(1 << p) for _ in range(h)]
    values = set()
    for x in range(1 << p):
        values.add(sum(((sum(x & term == term for term in row) +
                         (x & linear).bit_count()) % 2) << i
                       for i, (row, linear) in enumerate(zip(forms, perturbation))))
    ranks = [rank(matrix(form, p)) for form in all_forms]
    holes = 0
    for target in set(range(1 << h)) - values:
        # Retain this subsystem only if its projected target survives on all hyperplanes.
        if not all(target ^ v in values for v in range(1, 1 << h)):
            continue
        subspace = {0}
        for j in range(h):
            i = min(set(range(1 << h)) - subspace, key=ranks.__getitem__)
            assert ranks[i] <= 2 * (h + j - 1)
            subspace.update([i ^ old for old in subspace])
        holes += 1
    return holes


def main():
    rng = Random(4219)
    contractions = holes = 0
    for p in range(3, 9):
        pairs = [1 << i | 1 << j for i, j in combinations(range(p), 2)]
        for _ in range(160):
            rows = [{term for term in pairs if rng.randrange(2)} for _ in range(3)]
            holes += check_missing(rows, p, rng)
            contractions += check_contractions(rows, p)
            contractions += check_contractions(rows[:2] + [rows[0] ^ rows[1]], p)
    assert holes and contractions
    print(holes, "minimal missing-target perturbations;", contractions,
          "exterior coefficient and kernel containments")


if __name__ == "__main__":
    main()
