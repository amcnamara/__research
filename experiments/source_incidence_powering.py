"""Exact controls for projecting ternary clause patches onto source variables."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def assignment_mask(scope, row):
    return sum((row >> j & 1) << v for j, v in enumerate(scope))


def check_forests():
    path = ((0, 1, 2), (2, 3, 4), (4, 5, 6))
    star = ((0, 1, 2), (0, 3, 4), (0, 5, 6))
    count = affine_count = 0
    for clauses in (path, star):
        n = 7
        all_words = (1 << (1 << n)) - 1
        fibers = {}
        for width in range(4):
            for scope in combinations(range(n), width):
                mask = sum(1 << i for i in scope)
                for row in range(1 << width):
                    value = assignment_mask(scope, row)
                    fibers[scope, row] = sum(1 << w for w in range(1 << n) if w & mask == value)
        for bad_rows in product(range(8), repeat=len(clauses)):
            forbidden = dict(zip(clauses, bad_rows))
            valid = parity = all_words
            for clause, row in forbidden.items():
                valid &= ~fibers[clause, row]
                parity &= sum(fibers[clause, r] for r in range(8) if (r ^ row).bit_count() % 2)
            assert parity.bit_count() == 1 << (n - len(clauses))
            for (scope, row), fiber in fibers.items():
                assert bool(valid & fiber) == (forbidden.get(scope) != row)
                count += 1
                if len(scope) == 2:
                    assert (parity & fiber).bit_count() * 4 == parity.bit_count()
                    affine_count += 1
    return count, affine_count


def check_path_boundary():
    count = 0
    for k in range(2, 7):
        # The row list uses signed one-based indices, with shared variables first.
        leaves = iter(range(k, 2 * k + 2))
        clauses = [(1, next(leaves), next(leaves))]
        clauses.extend((-i, i + 1, next(leaves)) for i in range(1, k - 1))
        clauses.append((1 - k, next(leaves), next(leaves)))
        for leaf_assignment in range(1 << (k + 2)):
            pin = leaf_assignment << (k - 1)
            extendible = False
            for inner in range(1 << (k - 1)):
                word = inner | pin
                if all(any(bool(word >> (abs(lit) - 1) & 1) == (lit > 0) for lit in c)
                       for c in clauses):
                    extendible = True
                    break
            assert extendible == bool(leaf_assignment)
            count += 1
    return count


def check_matching_control():
    # Three matchings on three clones per variable. No pair of triples repeats a pair.
    triples = [(i, (i + shift) % 3, (2 * i + shift) % 3)
               for shift in range(3) for i in range(3)]
    for u, v in combinations(triples, 2):
        assert sum(a == b for a, b in zip(u, v)) <= 1
    checked = 0
    for box in product(combinations(range(3), 2), repeat=3):
        assert sum(all(i in part for i, part in zip(triple, box)) for triple in triples) >= 2
        checked += 1
    return checked


def sat(clauses):
    if not clauses:
        return True
    if () in clauses:
        return False
    shortest = min(clauses, key=len)
    literal = shortest[0]
    choices = (literal,) if len(shortest) == 1 else (literal, -literal)
    for chosen in choices:
        reduced = [tuple(x for x in row if x != -chosen) for row in clauses if chosen not in row]
        if sat(reduced):
            return True
    return False


def check_cyclic_source():
    # The lines in binary projective space give a ternary system with linear pair overlap.
    n = 63
    scopes = [(a, b, a ^ b) for a, b in combinations(range(1, n + 1), 2) if b < a ^ b]
    pair_counts = Counter(pair for c in scopes for pair in combinations(c, 2))
    assert len(pair_counts) == n * (n - 1) // 2 and set(pair_counts.values()) == {1}
    degrees = Counter(i for c in scopes for i in c)
    assert set(degrees.values()) == {31}
    # The normalized unsigned incidence Gram has diagonal 1/3 and constant off-diagonal.
    off = Fraction(1, 3 * 31)
    eigenvalues = [Fraction(1, 3) + (n - 1) * off] + [Fraction(1, 3) - off] * (n - 1)
    assert max(eigenvalues) == 1 and sum(eigenvalues) == Fraction(n, 3)
    for s in (Fraction(1, 4), Fraction(1, 2), Fraction(4, 7)):
        assert sum(e > s * s for e in eigenvalues) >= n * (Fraction(1, 3) - s * s) / (1 - s * s)
    rng = Random(41104)
    signed = [tuple(x if rng.getrandbits(1) else -x for x in row) for row in scopes]
    assert not sat(signed)
    return n, len(scopes)


if __name__ == "__main__":
    projected, paired = check_forests()
    print(f"{projected} forest projection rows and {paired} uniform pair fibers passed")
    print(f"{check_path_boundary()} sharp path pins, {check_matching_control()} majority boxes passed")
    n, m = check_cyclic_source()
    print(f"Unsatisfiable girth-six control verified on {n} variables and {m} clauses")
