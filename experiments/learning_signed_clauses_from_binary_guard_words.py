"""Read unknown signed ternary clauses from independent common-guard observations."""

from itertools import combinations
from math import gcd

from incidence_pairs_in_the_emitted_binary_guard import pair_ring_table


def mask_of(sites):
    return sum(1 << site for site in sites)


def determinant_coefficients(length, variable, clause):
    """Clear the known positive wire factors in the determinant normalized by its 00 entry."""
    (a, b), (c, d) = pair_ring_table(length, (variable, clause), 0)
    coeffs = (a*b*c, a*a*d, b*c*d)
    common = gcd(*coeffs)
    return tuple(x // common for x in coeffs)


def incidence_sign(counts, coefficients):
    """Use the thresholds +/-1/2, returning zero for an unresolved table."""
    base, clause, gate, both = counts
    if not base:
        return 0
    positive, negative, scale = coefficients
    twice_det = 2 * (base*both*positive - clause*gate*negative)
    threshold = base*base*scale
    return int(twice_det > threshold) - int(twice_det < -threshold)


def identify_pair(length, variable, clause, budget, read_counts):
    pair = (variable, clause)
    neighbors = {(u + step) % length for u in pair for step in (-1, 1)} - set(pair)
    fixed = mask_of(neighbors)
    free = tuple(i for i in range(length) if i not in neighbors and i not in pair)
    coeffs = determinant_coefficients(length, variable, clause)
    if len(free) <= 2*budget:
        return incidence_sign(read_counts(variable, clause, fixed | mask_of(free)), coeffs)

    # A true local context survives every refinement. Two candidate contexts always
    # fit in one test, so even on noisy data opposite robust signs cannot both win.
    measured = {}
    for first in combinations(free, budget):
        left = mask_of(first)
        others = tuple(i for i in free if not (left >> i) & 1)
        common = None
        for extra in combinations(others, budget):
            zeros = fixed | left | mask_of(extra)
            if zeros not in measured:
                measured[zeros] = incidence_sign(read_counts(variable, clause, zeros), coeffs)
            sign = measured[zeros]
            if sign == 0 or common is not None and sign != common:
                break
            common = sign
        else:
            return common
    return 0


def _dimensions(n, m, degree_bound):
    if type(n) is not int or type(m) is not int or n < 3 or m < 1 or n > 3*m:
        raise ValueError("expected a nonempty proper source with every old variable used")
    if type(degree_bound) is not int or not 1 <= degree_bound <= 2**200:
        raise ValueError("the original-strength guarantee requires a valid fixed degree bound")


def _assemble(n, m, degree_bound, read_sign):
    rows = []
    occurrences = [0]*n
    for j in range(m):
        row = []
        for v in range(n):
            sign = read_sign(v, n+j)
            if sign:
                row.append(sign*(v + 1))
                occurrences[v] += 1
        if len(row) != 3:
            return None
        rows.append(tuple(row))
    if min(occurrences) == 0 or max(occurrences) > degree_bound:
        return None
    return tuple(rows)


def read_signed_rows(n, m, degree_bound, read_counts):
    """The reader only asks for four observed frequencies with named other guards zero."""
    _dimensions(n, m, degree_bound)
    budget = 4*min(m, degree_bound)
    return _assemble(n, m, degree_bound,
                     lambda v,z: identify_pair(n+m, v, z, budget, read_counts))


def learn_guard_rows(n, m, degree_bound, histogram):
    """Supply integer counts of complete iid words in a common emission order at beta=256."""
    _dimensions(n, m, degree_bound)
    limit = 1 << (n + m)
    if any(type(x) is not int or not 0 <= x < limit or type(c) is not int or c < 0
           for x, c in histogram.items()):
        raise ValueError("expected nonnegative counts on the named guard words")

    def read_counts(v, z, zeros):
        variable_bit, clause_bit = 1 << v, 1 << z
        if zeros | variable_bit | clause_bit == limit-1:
            return tuple(histogram.get(x, 0) for x in
                         (0, clause_bit, variable_bit, variable_bit | clause_bit))
        found = [0]*4
        for x, count in histogram.items():
            if x & zeros == 0:
                found[2*((x >> v) & 1) + ((x >> z) & 1)] += count
        return found

    return read_signed_rows(n, m, degree_bound, read_counts)


def learn_from_atom_scores(n, m, degree_bound, score):
    """Separate pointwise interface. Query only zero, singleton and variable/clause pairs."""
    _dimensions(n, m, degree_bound)
    hist = {0: score(0)}
    hist.update((1 << i, score(1 << i)) for i in range(n + m))
    for v in range(n):
        for j in range(m):
            x = (1 << v) | (1 << (n+j))
            hist[x] = score(x)
    if any(w <= 0 for w in hist.values()):
        raise ValueError("point scores need one common positive scale")

    def read_sign(v, z):
        entries = tuple(hist[x] for x in (0, 1 << z, 1 << v, (1 << v) | (1 << z)))
        return incidence_sign(entries, determinant_coefficients(n+m, v, z))

    return _assemble(n, m, degree_bound, read_sign)


def read_single_clause_defects(counts):
    """One proper triple, ordered names 1,2,3, at beta >=64. The all-ones reading is immaterial."""
    if any(type(x) is not int or not 0 <= x < 16 or type(c) is not int or c < 0
           for x, c in counts.items()):
        raise ValueError("expected counts of four-bit guard words")
    reference = 12*counts.get(0, 0)
    signs = []
    for i in range(3):
        reading = counts.get(15 ^ (1 << i), 0)
        if reading == reference:
            return None
        signs.append(-(i+1) if reading > reference else i+1)
    return tuple(signs)
