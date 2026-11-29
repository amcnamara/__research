"""Recover a SAT word from shared finite-valued queries on sibling restrictions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from intersecting_physical_queries_on_sat_restrictions import printed_restriction
from three_gibbs_levels_on_adjacent_sat_restrictions import combine_gap_sources


def shifted(clauses, offset):
    return tuple(tuple(v + offset if v > 0 else v - offset for v in row) for row in clauses)


def four_prefix_switch(clauses, variables, prefixes):
    """At s=0 require the high address bit, and at s=1 the low address bit."""
    if (len(prefixes) != 4 or len(set(map(len, prefixes))) != 1
            or any(len(p) > variables or any(bit not in (0, 1) for bit in p) for p in prefixes)):
        raise ValueError("expected four equally long binary prefixes")
    if any(len(row) != 3 or len({abs(v) for v in row}) != 3
           or any(not 1 <= abs(v) <= variables for v in row) for row in clauses):
        raise ValueError("expected proper signed ternary clauses")
    rows = list(shifted(clauses, 3))
    for address, prefix in enumerate(prefixes):
        high_miss = -2 if address & 2 else 2
        low_miss = -3 if address & 1 else 3
        for site, bit in enumerate(prefix, 4):
            rows.append((high_miss, low_miss, site if bit else -site))
    pad = variables + 4
    for guard, address_bit in ((1, 2), (-1, 3)):
        rows.extend(((guard, address_bit, pad), (guard, address_bit, -pad)))
    return tuple(rows), pad


def response_relation(tables):
    """All vectors the private decoders can return at the same public query."""
    if not tables or not tables[0] or any(bit not in (0, 1) for table in tables for bit in table):
        raise ValueError("nonempty binary private decoding tables required")
    points = set()
    for column in zip(*tables, strict=True):
        point = 0
        for bit in column:
            point = 2 * point + bit
        points.add(point)
    return frozenset(points)


def matched_relation(rows, variables, tapes, emit):
    """emit(rows, variables, role, tape) returns the complete record and private table."""
    if len(tapes) != 2:
        raise ValueError("expected one tape at each sibling")
    w, left = emit(rows, variables, 0, tapes[0])
    v, right = emit(rows, variables, 1, tapes[1])
    if w != v:
        raise ValueError("the two complete public records differ")
    if len(left) > 3:
        raise ValueError("expected at most three replies")
    return response_relation((left, right))


def witness_from_missing(clauses, variables, missing):
    """missing receives only a proper switch formula and its number of sites."""
    prefixes = [()]
    for _ in range(variables):
        prefixes = [p + (bit,) for p in prefixes for bit in (0, 1)]
        while len(prefixes) >= 4:
            rows, sites = four_prefix_switch(clauses, variables, prefixes[:4])
            corner = missing(rows, sites)
            if type(corner) is not int or corner not in range(4):
                raise ValueError("expected an excluded pair of truth values")
            del prefixes[corner]
    for word in prefixes:
        if all(any(word[abs(v) - 1] == (v > 0) for v in row) for row in clauses):
            return word
    return None


def witness_from_matching_tapes(clauses, variables, matches, emit):
    def missing(rows, sites):
        relation = matched_relation(rows, sites, matches(rows, sites), emit)
        return next(a for a in range(4) if a not in relation)
    return witness_from_missing(clauses, variables, missing)


def witness_from_noisy_matches(clauses, variables, matches, emit, samples):
    """Use fresh equal tapes, then check the surviving leaves against the old clauses."""
    if type(samples) is not int or samples < 1:
        raise ValueError("expected a positive number of samples")
    def missing(rows, sites):
        records = Counter(matched_relation(rows, sites, matches(rows, sites), emit)
                          for _ in range(samples))
        return empirical_exclusion(2, records)
    return witness_from_missing(clauses, variables, missing)


# Each row lists the actual sibling answer pair at thermal symbols 0, 1 and 2.
KNOWN_MISSING = ((3, 2, 1), (3, 2, 0), (3, 1, 0), (2, 1, 0))


def physical_query_for_excluded_pair(clauses, variables, excluded, role, gap_compiler):
    """Use the certified exclusion to write two nested SAT tests, and the private decoder."""
    if excluded not in range(4) or role not in (0, 1):
        raise ValueError("expected a binary sibling role and a two-bit exclusion")
    left, right = (printed_restriction(clauses, variables, (bit,)) for bit in (0, 1))
    if excluded == 0:
        broad, narrow = left, left + shifted(right, variables + 2)
    elif excluded == 1:
        broad, narrow = left, right
    elif excluded == 2:
        broad, narrow = right, left
    else:
        broad, narrow = printed_restriction(clauses, variables, ()), left
    layout = combine_gap_sources(gap_compiler(broad), gap_compiler(narrow))
    return layout, tuple((point >> (1 - role)) & 1 for point in KNOWN_MISSING[excluded])


def nearest(point, relation):
    return min((point ^ corner).bit_count() for corner in relation)


def empirical_exclusion(width, observations):
    """Maximize average distance; observations is a relation-to-positive-count mapping."""
    size = 1 << width
    if (not observations or any(not code or len(code) >= size or weight <= 0
                                or any(a not in range(size) for a in code)
                                for code, weight in observations.items())):
        raise ValueError("expected nonempty proper relations of positive weight")
    return max(range(size), key=lambda a: sum(weight * nearest(a, code)
                                               for code, weight in observations.items()))


def extremal_code(width, replies):
    """Exact small-bank diagnostic. Translation permits fixing one codeword to zero."""
    size = 1 << width
    if width < 1 or not 1 <= replies <= size:
        raise ValueError("invalid bank dimensions")
    def distance(code):
        return sum(nearest(a, code) for a in range(size))
    code = min(((0,) + others for others in combinations(range(1, size), replies - 1)),
               key=distance)
    return code, Fraction(distance(code), width * size)
