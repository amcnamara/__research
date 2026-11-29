"""Low-degree identities for projected gate clauses on affine decision-tree leaves."""

from composed_degree_of_shared_boolean_gates import add, multiply, value


def restricted_coordinates(word, frame):
    return sum((((word & mask).bit_count() % 2) ^ flip) << j
               for j, (mask, flip) in enumerate(frame))


def axis_polynomials(frame, prime):
    result = []
    for mask, flip in frame:
        if prime != 2 and mask.bit_count() != 1:
            raise ValueError("odd-prime cells use signed coordinate decisions")
        linear = {1 << j: 1 for j in range(mask.bit_length()) if mask >> j & 1}
        result.append(add({0: 1}, linear, prime, -1) if flip else linear)
    return result


def multilinear_coefficients(values, prime):
    coefficients = list(values)
    n = (len(values)-1).bit_length()
    assert len(values) == 1 << n
    for j in range(n):
        bit = 1 << j
        for subset in range(1 << n):
            if subset & bit:
                coefficients[subset] = (coefficients[subset]-coefficients[subset ^ bit]) % prime
    return {m: c for m, c in enumerate(coefficients) if c}


def substitute(poly, names, prime):
    result = {}
    for mask, coefficient in poly.items():
        term = {0: coefficient}
        for j in range(mask.bit_length()):
            if mask >> j & 1:
                term = multiply(term, names[j], prime)
        result = add(result, term, prime)
    return result


def leaf_certificate(factors, frame, codimension, prime):
    """Write the failure product as a sum of mismatch times a lower-degree polynomial."""
    axes = axis_polynomials(frame, prime)
    size = 1 << len(frame)
    old_product = {0: 1}
    for poly in factors:
        old_product = multiply(old_product, poly, prime)
    transformed = [None]*size
    for x in range(size):
        y = restricted_coordinates(x, frame)
        assert transformed[y] is None
        transformed[y] = value(old_product, x, prime)
    monomials = multilinear_coefficients(transformed, prime)
    weights = [{} for _ in range(codimension)]
    active = (1 << codimension)-1
    for mask, coefficient in monomials.items():
        if mask & active == 0:
            raise ValueError("projected clause can fail in the leaf")
        first = (mask & -mask).bit_length()-1
        weights[first][mask ^ (1 << first)] = coefficient
    old_weights = [substitute(poly, axes, prime) for poly in weights]
    degree_sum = sum(max((m.bit_count() for m in f), default=0) for f in factors)
    reconstructed = {}
    for axis, weight in zip(axes, old_weights):
        assert all(m.bit_count()+1 <= degree_sum for m in weight)
        reconstructed = add(reconstructed, multiply(axis, weight, prime), prime)
    assert reconstructed == old_product
    return old_weights, old_product


def prefix_leaves(n):
    """Test x_0,...,x_(n-2) up to and including the first zero."""
    for zeros_at in range(n):
        decisions = [(i, 1) for i in range(zeros_at)]
        if zeros_at < n-1:
            decisions.append((zeros_at, 0))
        images = [{1 << i: 1} if i <= zeros_at else {} for i in range(1, n)]
        yield decisions, images


def prefix_and_pair_gates(raw_sites, old_count):
    gates = []
    previous = raw_sites[0]
    for site in raw_sites[1:]:
        gates.append(((previous, site), 8))
        previous = old_count+len(gates)-1
    for i in range(0, len(raw_sites)-1, 2):
        gates.append(((raw_sites[i], raw_sites[i+1]), 8))
    return gates
