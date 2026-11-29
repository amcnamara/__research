"""Occupied observation cells and exact bounded ordinary PC on small Boolean cubes."""

from collections import defaultdict

from composed_degree_of_shared_boolean_gates import add, multiply, truth_coefficients


def observation_cells(arity, answers, prime):
    """Return each occupied answer's set of words and its multilinear indicator."""
    if len(answers) != 1 << arity:
        raise ValueError("one answer per raw word is required")
    words = defaultdict(list)
    for x, answer in enumerate(answers):
        words[answer].append(x)
    result = {}
    for answer, cell in words.items():
        table = sum(1 << x for x in cell)
        coefficients = truth_coefficients(arity, table, prime)
        result[answer] = (cell, {i: a for i, a in enumerate(coefficients) if a})
    return result


def degree(poly):
    return max((m.bit_count() for m in poly), default=0)


def first_refutation_degree(arity, axioms, prime):
    """Minimum ordinary PC degree for multilinear premises, with Boolean axioms.

    Saturate each degree budget under linear combinations and multiplications
    whose operand has degree strictly below the budget. Boolean reduction of
    each such product is available within the same ordinary degree.
    """
    for cap in range(arity+2):
        basis = {}
        queue = []

        def insert(poly):
            while poly:
                top = max(poly, key=lambda m: (m.bit_count(), m))
                if top not in basis:
                    scale = pow(poly[top], -1, prime)
                    normalized = {m: scale*a % prime for m, a in poly.items()}
                    basis[top] = normalized
                    if top.bit_count() < cap:
                        queue.append(normalized)
                    return
                poly = add(poly, basis[top], prime, -poly[top])

        for axiom in axioms:
            if degree(axiom) <= cap:
                insert(axiom)
        while queue and 0 not in basis:
            row = queue.pop()
            for site in range(arity):
                insert(multiply(row, {1 << site: 1}, prime))
        if 0 in basis:
            return cap
    return None


def specialize_sites(poly, sites, word, prime):
    """Replace the selected coordinates by their literal Boolean values."""
    result = {}
    for mask, coefficient in poly.items():
        if mask & sites & ~word == 0:
            remainder = mask & ~sites
            result[remainder] = (result.get(remainder, 0)+coefficient) % prime
    return {m: c for m, c in result.items() if c}
