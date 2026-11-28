"""Check selector cuts with split source records and truncated quantum proposals."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

from coupled_ladder_selector_completion import physical_tables


def packed(bits):
    return sum(value << i for i, value in enumerate(bits))


def upper_root(value, scale):
    scaled = value.numerator * scale**2
    lower = isqrt(scaled // value.denominator)
    return lower + int(lower**2 * value.denominator < scaled)


def square_norm_upper(matrix):
    # Entrywise upper bounds on square roots and Collatz's positive-vector
    # test give a rational upper bound on the squared largest singular value.
    scale = 10**20
    roots = [[upper_root(p, scale) for p in row] for row in matrix]
    gram = [[sum(a*b for a, b in zip(left, right)) for right in roots] for left in roots]
    vector = [1] * len(gram)
    for _ in range(5):
        following = [sum(a*b for a, b in zip(row, vector)) for row in gram]
        bound = max(Fraction(new, old*scale**2) for new, old in zip(following, vector))
        vector = following
    return bound


def physical_cuts():
    # Four selectors on an interleaved miniature 341/342 ring. Two recorded
    # source bits set the local literals and an exterior boundary value.
    all_masses = {}
    determinants = []
    for x, y in product(range(2), repeat=2):
        tables, _, _ = physical_tables(2, x, y, x ^ y)
        table = tables[False]
        source_weight = 4 + x + 2*y + 7*(x == y)
        for selectors, mass in table.items():
            all_masses[(x, y, *selectors)] = source_weight * mass
        for first in (True, False):
            rows = {None: Counter()}
            for t, mass in table.items():
                current, future = (t[:2], t[2:]) if first else (t[2:], t[:2])
                rows[None][current] += mass
                rows.setdefault(current, Counter())[future] += mass
            for row in rows.values():
                total = sum(row.values())
                det = Fraction(row[0, 0]*row[1, 1] - row[0, 1]*row[1, 0], total**2)
                assert det > 0
                determinants.append(det)
    delta = min(determinants)**2
    total = sum(all_masses.values())
    target = {word: Fraction(mass, total) for word, mass in all_masses.items()}
    largest = 0
    cuts = 0
    for a, b, source in product((2, 3), (4, 5), range(4)):
        left = [i for i in range(2) if source & (1 << i)] + [a, b]
        right = [i for i in range(6) if i not in left]
        matrix = [[0] * (1 << len(right)) for _ in range(1 << len(left))]
        for word, probability in target.items():
            matrix[packed(word[i] for i in left)][packed(word[i] for i in right)] = probability
        upper = square_norm_upper(matrix)
        assert upper <= (1-delta)**2
        largest = max(largest, upper)
        cuts += 1
    return target, cuts, len(determinants), 1-largest


def measured_diagonal(coefficients, shift):
    # Local Walsh measurements on d-by-d systems. Each side drops its lowest
    # output bit, and the right side permutes its observed labels.
    dim = len(coefficients)
    size = dim // 2
    norm = sum(c*c for c in coefficients)
    numerators = [sum(c * (-1)**((i & mask).bit_count()) for i, c in enumerate(coefficients))**2
                  for mask in range(dim)]
    assert sum(numerators) == dim*norm
    diagonal = []
    for x in range(size):
        # Offset the right label with an invertible local map varying across x.
        right = (3*x + shift) % size
        diagonal.append(sum(Fraction(numerators[(2*x+a) ^ (2*right+b)], dim**2 * norm)
                            for a, b in product(range(2), repeat=2)))
    return diagonal


def check_truncations():
    cases = nontrivial = 0
    for size in (8, 16, 32):
        dim = 2*size
        profiles = []
        for j in range(3):
            coefficients = [(-1 if (i+j) % 3 == 0 else 1) * (1+(3*i+j)%5)
                            for i in range(dim)]
            coefficients[j] *= 13
            coeff_squares = sorted((c*c for c in coefficients), reverse=True)
            profiles.append((measured_diagonal(coefficients, j), coeff_squares))
        for weights in ((Fraction(1),), (Fraction(1, 3), Fraction(2, 3)),
                        (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6))):
            components = list(zip(weights, profiles))
            diagonal = [sum(w*probs[x] for w, (probs, _) in components) for x in range(size)]
            assert all(diagonal)
            moment = sum(1/(size**2*p) for p in diagonal)
            for rank in (1, 2, 4, 8):
                tail = sum(w * Fraction(sum(squares[rank:]), sum(squares))
                           for w, (_, squares) in components)
                head = Fraction(len(weights)*rank, size)
                # 1/sqrt(C) <= sqrt(head) + sqrt(tail); use rational arithmetic.
                excess = 1/moment - head - tail
                assert excess <= 0 or excess**2 <= 4*head*tail
                gap = 1-head-tail
                nontrivial += gap > 0 and gap**2 > 4*head*tail
                cases += 1
    assert nontrivial
    return cases, nontrivial


def check_flag(target):
    cases = 0
    for atom, probability in target.items():
        for budget in (1, 4, 16, 64):
            epsilon = Fraction(1, budget)
            law = {x: epsilon*p + (1-epsilon)*(x == atom) for x, p in target.items()}
            moment = sum(p*p/law[x] for x, p in target.items())
            explicit = (1-probability)/epsilon + probability**2/law[atom]
            assert sum(law.values()) == 1 and moment == explicit <= budget
            cases += 1
    return cases


if __name__ == "__main__":
    target, cuts, tables, gap = physical_cuts()
    print(f"Certified {cuts} split-source physical cut norms from {tables} positive conditional determinants.")
    print(f"Smallest certified squared-norm deficit across those cuts: {float(gap):.8g}.")
    cases, nontrivial = check_truncations()
    print(f"Checked {cases} coherent head/tail moment bounds; {nontrivial} have affinity bound below one.")
    print(f"Verified {check_flag(target)} flagged exact-target comparisons at four budgets.")
