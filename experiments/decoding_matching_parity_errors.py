"""Binary projections of the matching-error equations of switched ternary rows."""

from itertools import combinations

from affine_product_side_search import solve_rows
from near_parity_signs_for_blind_row_bases import row_neighbors


def multiplied_terms(left, right):
    """Multiply squarefree Boolean polynomials represented by monomial support masks."""
    terms = set()
    for a in left:
        for b in right:
            term = a | b
            if term in terms:
                terms.remove(term)
            else:
                terms.add(term)
    return terms


def lifted_pivots(scopes, right_sides, degree):
    """Echelon form in the Boolean monomial basis, with the constant at bit zero.

    The low pivots describe the exact affine projection onto raw bits.
    """
    if degree not in (2, 3):
        raise ValueError("expected degree two or three")
    if len(scopes) != len(right_sides) or any(b not in (0, 1) for b in right_sides):
        raise ValueError("one binary right side per row is required")
    n = max(abs(v) for row in scopes for v in row)
    bits = tuple(1 << j for j in range(n))
    index = {0: 0}
    for size in range(1, degree + 1):
        for term in combinations(bits, size):
            index[sum(term)] = len(index)
    errors = []
    for row, b in zip(scopes, right_sides):
        terms = {1 << (abs(v) - 1) for v in row}
        if len(terms) != 3:
            raise ValueError("expected three distinct sites in each row")
        if b:
            terms.add(0)
        errors.append(terms)
    multipliers = (0,) if degree == 2 else (0, *bits)
    pivots = {}
    for i, neighbors in enumerate(row_neighbors(scopes)):
        for j in sorted(neighbors):
            if j <= i:
                continue
            quadratic = multiplied_terms(errors[i], errors[j])
            for multiplier in multipliers:
                vector = 0
                for term in quadratic:
                    vector ^= 1 << index[term | multiplier]
                while vector:
                    pivot = vector.bit_length() - 1
                    if pivot not in pivots:
                        pivots[pivot] = vector
                        break
                    vector ^= pivots[pivot]
    return index, pivots


def projected_equations(scopes, right_sides, degree):
    _, pivots = lifted_pivots(scopes, right_sides, degree)
    n = max(abs(v) for row in scopes for v in row)
    return tuple(pivots[i] for i in sorted(pivots) if i <= n), len(pivots)


def projected_fiber(scopes, right_sides, degree=2):
    """Particular raw word and independent directions, or None if inconsistent."""
    equations, _ = projected_equations(scopes, right_sides, degree)
    n = max(abs(v) for row in scopes for v in row)
    result = solve_rows(((row >> 1, row & 1) for row in equations), n)
    if result is None:
        return None
    origin, directions = result
    return origin, tuple(d for d in directions if d)


def switched_packet_cycle(length):
    """Unsigned degree-15 scopes for the switched Latin-packet control."""
    if length < 5 or length % 2 != 1:
        raise ValueError("expected an odd cycle of length at least five")
    scopes = []
    for i in range(length):
        for shift in range(3):
            a, b, c = i, length + (i+shift)%length, 2*length + (i+2*shift)%length
            scopes.extend((5*a+u+1, 5*b+v+1, 5*c+(u+v)%5+1)
                          for u in range(5) for v in range(5))
    return tuple(scopes)
