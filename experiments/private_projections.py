"""Compare private elimination, minor ranks and affine pinning on small cubes."""
from collections import Counter
from itertools import combinations
from random import Random


def basis(words):
    pivots = {}
    for word in words:
        while word:
            bit = word.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = word
                break
            word ^= pivots[bit]
    return list(pivots.values())


def span(vectors):
    points = {0}
    for vector in vectors:
        points |= {x ^ vector for x in points}
    return points


def site_masks(word, sites):
    return [(word >> (2 * i)) & 3 for i in range(sites)]


def rank_on(points, sites):
    mask = sum(3 << (2 * i) for i in sites)
    return len(basis(word & mask for word in points))


def determinant(a, b):
    return ((a & (b >> 1)) ^ (b & (a >> 1))) & 1


def test_case(offset, rows, sites, counts):
    ambient = span(rows)
    solutions = {offset ^ x for x in ambient if all(site_masks(offset ^ x, sites))}
    anchor = min(solutions, default=0)
    differences = {x ^ anchor for x in solutions}
    flat = bool(solutions) and span(basis(differences)) == differences
    indices = list(range(sites))
    all_subsets = [s for k in range(sites + 1) for s in combinations(indices, k)]
    if flat:
        counts['affine instances'] += 1
        for h in range(len(basis(differences)) + 1):
            tangent = basis(differences)[:h]
            selected = []
            tests = []
            for i in indices:
                for bit in (2 * i, 2 * i + 1):
                    row = sum(((v >> bit) & 1) << j for j, v in enumerate(tangent))
                    if len(basis([*tests, row])) > len(tests):
                        selected.append(bit)
                        tests.append(row)
                        break
            assert len(selected) == h
            fiber = {x for x in solutions if all((x >> bit) & 1 for bit in selected)}
            assert len(fiber) << h == len(solutions)
            assert {x ^ v for x in fiber for v in span(tangent)} == solutions
            counts['pinning sections'] += 1
    for shift in ambient - {0}:
        delta = site_masks(shift, sites)
        support = [i for i in indices if delta[i]]
        if len(support) != 2:
            continue
        i, j = support
        pair_mask = (3 << (2 * i)) | (3 << (2 * j))
        other = [k for k in indices if k not in support]
        projected = set()
        for v in ambient:
            w = offset ^ v
            x = w & pair_mask
            bad = delta[j] << (2 * j)
            if (x ^ bad) not in (0, shift) and all((w >> (2 * k)) & 3 for k in other):
                projected.add(min(w, w ^ shift))
        assert projected == {min(w, w ^ shift) for w in solutions}
        counts['pair projections'] += 1
        if not flat:
            continue
        tangent_shift = shift in differences
        varies_i = rank_on(differences, [i])
        varies_j = rank_on(differences, [j])
        if varies_i and varies_j:
            for w in solutions:
                parts = site_masks(w, sites)
                assert determinant(parts[i], delta[i]) ^ determinant(parts[j], delta[j]) == int(not tangent_shift)
            counts['variable-pair identities'] += 1
        deleted = i if tangent_shift or not varies_i or varies_j else j
        kept = j if deleted == i else i
        proj_anchor = min(projected)
        proj_diffs = {x ^ proj_anchor for x in projected}
        assert span(basis(proj_diffs)) == proj_diffs
        for retained in all_subsets:
            if deleted in retained:
                continue
            mask = sum(3 << (2 * k) for k in retained)
            if kept in retained:
                mask |= pair_mask
            # Reduction modulo the shift uses its leading bit and is linear.
            new_rank = len(basis(x & mask for x in proj_diffs))
            old_rank = rank_on(differences, retained)
            if tangent_shift:
                old_rank = rank_on(differences, [*retained, deleted]) - 1
            assert old_rank == new_rank
        counts['minor checks'] += 1


def code_checks():
    rng = Random(417)
    tested = 0
    for sites in range(1, 7):
        for _ in range(25):
            words = span(rng.sample(range(1 << sites), rng.randrange(sites + 1)))
            dual = [c for c in range(1, 1 << sites)
                    if all((c & w).bit_count() % 2 == 0 for w in words)]
            circuits = [c for c in dual if not any(d != c and d & c == d for d in dual)]
            for flags in range(1 << sites):
                for demand in range(1 << sites):
                    actual = any((demand ^ w) & flags == 0 for w in words)
                    listed = all((c & flags) != c or (c & demand).bit_count() % 2 == 0 for c in circuits)
                    assert actual == listed
                    tested += 1
    return tested


def main():
    counts = Counter()
    # Each truth relaxation on two pairs appears, along with all its translates.
    subspaces = set()
    spaces = {frozenset({0})}
    for _ in range(5):
        subspaces.update(spaces)
        spaces = {frozenset(set(s) | {x ^ v for x in s})
                  for s in spaces for v in range(1, 16) if v not in s}
    for space in subspaces:
        for offset in {min(x ^ y for y in space) for x in range(16)}:
            test_case(offset, basis(space), 2, counts)
    rng = Random(416)
    for sites in (3, 4, 5):
        for _ in range(300):
            rows = [rng.randrange(1, 1 << (2 * sites))
                    for _ in range(rng.randrange(1, sites + 3))]
            test_case(rng.randrange(1 << (2 * sites)), rows, sites, counts)
    counts['code projection boundaries'] = code_checks()
    print(dict(counts))


if __name__ == '__main__':
    main()
