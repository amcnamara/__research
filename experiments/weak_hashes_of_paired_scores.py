"""Decode weak numerical hash predictions on fixed registered paired prints, using soft weights."""

from fractions import Fraction
from math import comb

from average_and_pointwise_projective_support import registered_moduli
from one_random_hash_of_a_paired_score import (
    anchor_tournament, binary_spectrum, exterior_factor, permanent_from_hash_measurements,
    physical_hash_queries,
)
from prime_field_curve_lists import PrimeField, expand_prime, kernel_vector
from weak_literal_advice import polynomial_roots


FIELD_BUDGET = 1 << 17


def visible_predictor(active, sites, rng, zero_guards=(), guess_residue=False):
    """Use the public exterior and any supplied fixed-zero head sites (zero-based indices)."""
    guards = tuple(zero_guards)

    def predict(prime, rows, activities, h):
        if any(activities[j][0] == 0 for j in guards):
            return 0
        if not exterior_factor(prime, activities[active:], sites-active):
            return 0
        if guess_residue:
            return (h & rng.randrange(prime)).bit_count() % 2
        return rng.randrange(2)

    return predict


def walsh_multiplicities(prime, bit_oracle, restore, scale):
    """Positive Walsh reliabilities, transported to raw field labels and rounded down."""
    spectrum = binary_spectrum(prime, bit_oracle)
    result = {}
    for label, value in enumerate(spectrum[:prime]):
        multiplicity = scale*value // len(spectrum)
        if multiplicity > 0:
            result[label*restore % prime] = multiplicity
    return result


def physical_multiplicities(core, active, triples, predict, rng, scale):
    def live(prime, bit_oracle, restore):
        return walsh_multiplicities(prime, bit_oracle, restore, scale)

    return physical_hash_queries(core, active, triples, predict, rng, live, lambda: {0: scale}, dict)


def interpolation_terms(cost, degree, width):
    """The first weighted-degree triangle with more monomials than interpolation equations."""
    width = min(cost, width)

    def count(bound):
        return sum(max(0, bound-degree*j+1) for j in range(width+1))

    low, high = 0, cost
    while low < high:
        middle = (low+high)//2
        if count(middle) > cost:
            high = middle
        else:
            low = middle+1
    terms = [(i, j) for j in range(width+1) for i in range(low-degree*j+1)]
    return low, terms


def soft_curve_list(samples, degree, prime, width):
    """Return all bounded-degree curves whose total received multiplicity exceeds the cutoff."""
    if degree < 0 or width < 1 or len({x % prime for x, _ in samples}) != len(samples):
        raise ValueError("need a positive list width, distinct indices and a nonnegative degree")
    points = [(t, y, k) for t, labels in samples for y, k in labels.items() if k]
    if any(not 0 <= y < prime or k < 0 for _, y, k in points):
        raise ValueError("need nonnegative multiplicities on canonical field labels")
    cost = sum(k*(k+1)//2 for _, _, k in points)
    if not cost:
        return []
    bound, terms = interpolation_terms(cost, degree, width)
    rows = []
    for t, y, k in points:
        for a in range(k):
            for b in range(k-a):
                rows.append([
                    (comb(i, a)*comb(j, b)*pow(t, i-a, prime)*pow(y, j-b, prime)) % prime
                    if i >= a and j >= b else 0 for i, j in terms])
    kernel = kernel_vector(rows, prime)
    q = {term: value for term, value in zip(terms, kernel, strict=True) if value}
    field = PrimeField(prime)
    roots = polynomial_roots(q, degree+1, field, expand_prime)
    return sorted(g for g in roots
                  if sum(labels.get(field.evaluate(g, t), 0) for t, labels in samples) > bound)


def inverse_dyadic_excess(size_root, alpha, coefficient):
    """Round the promised c*N^-alpha downward to an inverse power of two with integer tests."""
    alpha, coefficient = Fraction(alpha), Fraction(coefficient)
    if size_root < 1 or alpha < 0 or not 0 < coefficient <= Fraction(1, 2):
        raise ValueError("need a positive size root, nonnegative exponent and 0 < c <= 1/2")
    target = size_root**(3*alpha.numerator) * coefficient.denominator**alpha.denominator
    inverse = 1
    while (inverse*coefficient.numerator)**alpha.denominator < target:
        inverse *= 2
    return inverse


def first_dilution(active, alpha, coefficient):
    """Use a monotone lower bound that covers every subsequent registered size, including roundoff."""
    alpha, coefficient = Fraction(alpha), Fraction(coefficient)
    if active < 1 or not 0 <= alpha < Fraction(1, 6) or not 0 < coefficient <= Fraction(1, 2):
        raise ValueError("the certified schedule needs active sites, 0 <= alpha < 1/6, 0 < c <= 1/2")
    exponent = 1-6*alpha
    required = Fraction(FIELD_BUDGET*(active+1), 8*coefficient**2)
    root = active+16
    while root**exponent.numerator * required.denominator**exponent.denominator < (
            required.numerator**exponent.denominator):
        root *= 2
    return (root-16-active+2)//3


def weak_hash_schedule(active, count_bits, alpha, coefficient):
    start = first_dilution(active, alpha, coefficient)
    for offset, prime in registered_moduli(active+3*start, count_bits, stride=3):
        yield start+offset, prime


def permanent_from_weak_hashes(matrix, predict, rng, alpha, coefficient):
    """Use a per-print excess c*N^-alpha above its visible zero-exterior baseline."""
    def schedule(active, count_bits):
        return weak_hash_schedule(active, count_bits, alpha, coefficient)

    def prepare_trial(core, active, triples, prime, verifies):
        inverse = inverse_dyadic_excess(active+3*triples+16, alpha, coefficient)
        if prime-1 < FIELD_BUDGET*(active+1)*inverse**2:
            raise ArithmeticError("registered field is too small for the promised excess")
        scale, width = 4*inverse, 16*inverse**2
        received = physical_multiplicities(core, active, triples, predict, rng, scale)
        repeats = 2*(128*prime*(1+4*active)).bit_length()+1

        def list_restrictions(samples, degree, p):
            return soft_curve_list(samples, degree, p, width)

        return lambda target: anchor_tournament(target, prime, received, verifies, rng,
                                               repeats, list_restrictions)

    return permanent_from_hash_measurements(matrix, schedule, prepare_trial)
