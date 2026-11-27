"""Finite controls for existential determinant-sign obstructions on binary fibers."""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def determinant(columns):
    basis = {}
    for col in columns:
        while col:
            top = col.bit_length() - 1
            if top not in basis:
                basis[top] = col
                break
            col ^= basis[top]
        else:
            return 0
    return 1


def masks_of_weight(n, k):
    return [sum(1 << i for i in ix) for ix in combinations(range(n), k)]


def affine_forms_check(rng):
    # Arbitrary coefficients on all minors, on a three-dimensional ambient space.
    checks = 0
    for j in (1, 2, 3):
        n = 3
        inputs = list(product(range(1 << n), repeat=j))
        columns = {}
        for k in range(j + 1):
            for sites in combinations(range(j), k):
                for rows in masks_of_weight(n, k):
                    table = sum(determinant(tuple(args[i] & rows for i in sites)) << m
                                for m, args in enumerate(inputs))
                    columns.setdefault(k, []).append(table)
        lower = sum((columns[k] for k in range(j)), [])
        minimum = Fraction(1)
        for k in range(1, j + 1):
            minimum *= 1 - Fraction(1, 1 << k)
        for top in range(1, 1 << len(columns[j])):
            for trial in range(1 << len(lower)) if len(lower) < 9 else range(512):
                mask = trial if len(lower) < 9 else rng.randrange(1 << len(lower))
                table = 0
                for i, values in enumerate(columns[j]):
                    if top >> i & 1:
                        table ^= values
                for i, values in enumerate(lower):
                    if mask >> i & 1:
                        table ^= values
                density = Fraction(table.bit_count(), len(inputs))
                assert minimum <= density <= 1 - minimum
                checks += 1
    return checks


def private_conditioning(rng):
    # Two private one-site blocks; arbitrary two-site hidden fibers can overlap.
    # Z2 multilinearity lets us verify the characteristic-function identity exactly.
    cases = 0
    for _ in range(110):
        hidden = [[rng.randrange(16) for _ in range(2)] for _ in range(2)]
        baseline = [rng.randrange(16) for _ in range(2)]
        tails = [rng.randrange(1, 16) for _ in range(2)]
        default = rng.randrange(16)

        def evaluate(word_mask, choices):
            total = 0
            for word in range(4):
                if word_mask >> word & 1:
                    total ^= determinant(choices + [hidden[0][word & 1], hidden[1][word >> 1]])
            return total

        base = evaluate(default, baseline)
        first = [evaluate(tails[0], [x, baseline[1]]) for x in range(16)]
        second = [evaluate(tails[1], [baseline[0], x]) for x in range(16)]
        joint = sum((-1) ** (base ^ u ^ v) for u, v in product(first, second))
        assert joint == (-1) ** base * (16 - 2 * sum(first)) * (16 - 2 * sum(second))
        assert sum(first) in (0, 8) and sum(second) in (0, 8)
        cases += 1
    return cases


def projection_check():
    n = 4
    # SAT sources translated to include 0000, sampled exhaustively on a four-cycle.
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    total = 0
    for forbidden in product(range(4), repeat=len(edges)):  # zero means no clause.
        words = [x for x in range(1 << n) if all(code == 0 or
                 ((x >> u & 1) | ((x >> v & 1) << 1)) != code
                 for (u, v), code in zip(edges, forbidden))]
        for triple in combinations(range(n), 3):
            proj = {tuple((x >> i) & 1 for i in triple) for x in words}
            pairs = list(combinations(range(3), 2))
            levels = [{(w[i], w[j]) for w in proj} for i, j in pairs]
            assert proj == {w for w in product(range(2), repeat=3) if
                            all((w[i], w[j]) in lev for (i, j), lev in zip(pairs, levels))}
            total += 1
    return total


def fusion_check():
    total = 0
    for length in range(2, 9):
        for w in range(1 << length):
            bits = [(w >> i) & 1 for i in range(length)]
            assert all(bits[i] <= bits[(i + 1) % length] for i in range(length)) == (len(set(bits)) == 1)
            top_rows = [(int(i > 0) << max(i - 1, 0)) | (int(i < length - 1) << i)
                        for i in range(length)]
            cols = [c | x << (length - 1) for c, x in zip(top_rows, bits)]
            assert determinant(cols) == (sum(bits) % 2)
            total += 1
    return total


if __name__ == '__main__':
    rng = Random(528661)
    print('affine alternating forms', affine_forms_check(rng))
    print('conditionally independent fibers', private_conditioning(rng))
    print('semantic triple projections', projection_check())
    print('cyclic fusions and parity selectors', fusion_check())
