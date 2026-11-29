"""Prime-field Sudan interpolation, curve lists with a hidden anchor and ordinary unique correction."""

from math import comb, isqrt

from counting_witnesses_from_prime_field_scores import _value, decoded_constant
from weak_literal_advice import polynomial_roots


class PrimeField:
    def __init__(self, prime):
        self.q = prime

    def evaluate(self, coefficients, x):
        return _value(coefficients, x, self.q)


def expand_prime(polynomial, c, field):
    coefficients = {}
    for (a, b), weight in polynomial.items():
        for j in range(b+1):
            term = weight*comb(b, j)*pow(c, b-j, field.q)
            key = a+j, j
            coefficients[key] = (coefficients.get(key, 0)+term) % field.q
    return {key: v for key, v in coefficients.items() if v}


def kernel_vector(matrix, prime):
    """Solve the underdetermined interpolation system over the actual prime field."""
    width = len(matrix[0])
    pivots = []
    for col in range(width):
        i = len(pivots)
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][col]), None)
        if pivot is None:
            continue
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        divisor = pow(matrix[i][col], -1, prime)
        matrix[i] = [v*divisor % prime for v in matrix[i]]
        for j in range(i+1, len(matrix)):
            row = matrix[j]
            factor = row[col]
            if factor:
                matrix[j] = [(a-factor*b) % prime for a, b in zip(row, matrix[i])]
        pivots.append(col)
    free = next(j for j in range(width) if j not in pivots)
    answer = [0]*width
    answer[free] = 1
    for i in reversed(range(len(pivots))):
        col = pivots[i]
        answer[col] = -sum(matrix[i][j]*answer[j] for j in range(col+1, width)) % prime
    return answer


def curve_list(samples, degree, prime):
    """List every polynomial beating the rectangular interpolation degree bound."""
    length = len(samples)
    if not length or degree < 0 or len({x % prime for x, _ in samples}) != length:
        raise ValueError("need distinct field indices and a nonnegative degree")
    width = min(64, max(1, isqrt(length//max(1, degree))))
    x_degree = length//(width+1)
    terms = [(i, j) for j in range(width+1) for i in range(x_degree+1)]
    matrix = []
    for x, y in samples:
        xp = [pow(x, i, prime) for i in range(x_degree+1)]
        yp = [pow(y, j, prime) for j in range(width+1)]
        matrix.append([xp[i]*yp[j] % prime for i, j in terms])
    coefficients = kernel_vector(matrix, prime)
    q = {term: value for term, value in zip(terms, coefficients) if value}
    field = PrimeField(prime)
    roots = polynomial_roots(q, degree+1, field, expand_prime)
    limit = x_degree+width*degree
    return [g for g in sorted(roots) if sum(field.evaluate(g, x) == y for x, y in samples) > limit]


def along(target, linear, quadratic, t, prime):
    return tuple((u+t*(a+t*b)) % prime for u, a, b in zip(target, linear, quadratic, strict=True))


def anchored_labels(target, anchor, degree, prime, received, rng, list_decoder=curve_list):
    """Return all unambiguously labeled curve constants at the same hidden field index."""
    r = rng.randrange(1, prime)
    inverse = pow(r, -1, prime)
    quadratic = [rng.randrange(prime) for _ in target]
    linear = [(a-u-r*r*b)*inverse % prime for u, a, b in zip(target, anchor, quadratic, strict=True)]
    samples = [(t, received(along(target, linear, quadratic, t, prime))) for t in range(1, prime)]
    matches = {}
    for g in list_decoder(samples, 2*degree, prime):
        label = _value(g, r, prime)
        matches[label] = None if label in matches else g[0]
    return {label: c for label, c in matches.items() if c is not None and c != 0}


def corrected_anchor_table(target, anchor, degree, prime, received, rng, list_decoder=curve_list):
    """Use a separate curve to turn every average-good anchor trial into a pointwise oracle."""
    length = 16*(degree+1)+1
    if prime <= length:
        raise ValueError("the field must supply distinct correction indices")
    linear = [rng.randrange(prime) for _ in target]
    quadratic = [rng.randrange(prime) for _ in target]
    tables = [anchored_labels(along(target, linear, quadratic, t, prime), anchor, degree, prime,
                              received, rng, list_decoder) for t in range(1, length+1)]
    result = {}
    for label in {y for table in tables for y in table}:
        samples = [(i, table.get(label, 0)) for i, table in enumerate(tables, 1)]
        value = decoded_constant(samples, 2*degree, prime)
        if value is not None and value != 0:
            result[label] = value
    return result
