"""Check signed clause histograms, the native loss, and optimal adaptive parity reads."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb

from check_affine_xor_path_evidence import decode, direct_loss, encode, evidence_rows, satisfies


def cyclic_scopes(size):
    """The circulant with row polynomial 1 + t + t^2 is invertible if 3 ∤ size."""
    assert size >= 4 and size % 3
    return [tuple(1 + (i + j) % size for j in range(3)) for i in range(size)]


def clauses_for(scopes, charges):
    clauses = []
    for i, scope in enumerate(scopes):
        charge = (charges >> i) & 1
        for corner in range(8):
            if corner.bit_count() % 2 != charge:
                clauses.append(tuple(-v if corner >> j & 1 else v for j, v in enumerate(scope)))
    return clauses


def check_literal_family():
    cases = 0
    for size in (4, 5):
        scopes = cyclic_scopes(size)
        expected_queries = set(range(1 << size))
        for charges in range(1 << size):
            clauses = clauses_for(scopes, charges)
            rows = evidence_rows(clauses)
            assert len(clauses) == len(set(clauses)) == 4 * size
            assert set(Counter(abs(lit) for clause in clauses for lit in clause).values()) == {12}
            assert all(1 <= mask.bit_count() <= 3 for mask, _ in rows)
            for i in range(size):
                packet = clauses[4*i:4*i+4]
                signs = [sum((lit < 0) << j for j, lit in enumerate(clause)) for clause in packet]
                for subset in range(1, 7):
                    projected = Counter(word & subset for word in signs)
                    assert set(projected.values()) == {4 >> subset.bit_count()}
                    assert len(projected) == 1 << subset.bit_count()
            values_seen = set()
            for word in range(1 << size):
                assignment = {v: (word >> (v-1)) & 1 for v in range(1, size+1)}
                prediction = sum((sum(assignment[v] for v in scope) % 2) << i
                                 for i, scope in enumerate(scopes))
                values_seen.add(prediction)
                loss = direct_loss(clauses, assignment)
                assert loss == (prediction ^ charges).bit_count()
                code = encode(clauses, assignment)
                assert satisfies(rows, code)
                assert decode(clauses, code) == assignment
                assert code.bit_count() == 12 * size + 4 * loss
                cases += 1
            assert values_seen == expected_queries
    return cases


def ball_count(dimension, radius):
    return sum(comb(dimension, j) for j in range(min(radius, dimension) + 1))


def optimal_tree_counts(size, radius):
    """Optimize every adaptive linear split and every final word under uniform charges."""
    words = range(1 << size)
    full = (1 << len(words)) - 1
    halfspaces = [sum(1 << w for w in words if (w & mask).bit_count() % 2)
                  for mask in range(1, 1 << size)]
    balls = [sum(1 << w for w in words if (w ^ center).bit_count() <= radius)
             for center in words]

    @cache
    def solve(fiber, remaining):
        direct = max((fiber & ball).bit_count() for ball in balls)
        if remaining == 0 or direct == fiber.bit_count():
            return direct
        best = direct
        for right in {fiber & halfspace for halfspace in halfspaces}:
            if right and right != fiber:
                best = max(best, solve(right, remaining-1) + solve(fiber ^ right, remaining-1))
        return best

    return [solve(full, reads) for reads in range(size + 1)]


def check_optimal_trees():
    cases = 0
    for size in range(1, 6):
        for radius in range(size + 1):
            for reads, actual in enumerate(optimal_tree_counts(size, radius)):
                assert actual == (1 << reads) * ball_count(size - reads, radius)
                cases += 1
    return cases


def check_reference_and_envelope():
    comparisons = 0
    scopes = cyclic_scopes(4)
    # A warmer rational odds tests the identities without a near-deterministic draw.
    for odds in (Fraction(2, 3), Fraction(1, 5), Fraction(1, 2**89)):
        for charges in (0, 3, 9, 15):
            clauses = clauses_for(scopes, charges)
            coefficients = Counter()
            for word in range(16):
                assignment = {v: (word >> (v-1)) & 1 for v in range(1, 5)}
                loss = direct_loss(clauses, assignment)
                coefficients[loss] += odds ** encode(clauses, assignment).bit_count()
            normalization = sum(coefficients.values())
            error = odds**4 / (1 + odds**4)
            assert normalization == odds**48 * (1 + odds**4)**4
            assert all(mass / normalization == comb(4, j) * error**j * (1-error)**(4-j)
                       for j, mass in coefficients.items())
            comparisons += len(coefficients)
    assert Fraction(65537, 65536)**1000 < 2
    assert Fraction(340, 2048) - Fraction(28, 200) - Fraction(1, 1000) > Fraction(1, 40)
    return comparisons


if __name__ == "__main__":
    print(f"{check_literal_family():,} signed old assignments and physical syndrome words")
    print(f"{check_optimal_trees()} exact optima over adaptive linear decision trees")
    print(f"{check_reference_and_envelope()} thermal loss probabilities and the all-size exponent")
    for reads in (0, 32, 64, 96, 128):
        probability = Fraction(ball_count(128-reads, 31), 1 << (128-reads))
        print(f"128 charges, {reads:3d} reads, native passing probability {float(probability):.12g}")
