"""Proper sources and binary-character tests for unequal categories of two related Gibbs records."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations

from affine_selector_fourier_groups import affine_space
from pinned_gate_sign_cnf import zero_pad_rows
from reprinting_ordinary_loss_at_binary_rank import proper_rows


def or_gate(rows, left, right, output, zero):
    """Append a proper ternary encoding of the disjunction of two signed inputs."""
    rows.extend(((left, right, -output), (-left, output, zero), (-right, output, zero)))


def guard_formula(rows, clauses, inputs, guard, zero, first_helper):
    """All old inputs vanish at an inactive guard. The clause helpers are uniquely determined."""
    for v in inputs:
        rows.append((guard, -v, zero))
    for j, (left, right, last) in enumerate(clauses):
        helper = first_helper+j
        or_gate(rows, left, right, helper, zero)
        rows.append((-guard, helper, last))
    return first_helper+len(clauses)


@dataclass(frozen=True)
class PaddedSource:
    clauses: tuple
    variables: int
    free_sites: tuple
    fallback: int


def padded_source(clauses, variables, free_count):
    """Exactly one fallback, and an independent free pad on every satisfying original word."""
    clauses, variables = proper_rows(clauses, variables)
    if free_count < 1:
        raise ValueError("a positive pad length is required")
    guard = variables+1
    free = tuple(range(guard+1, guard+1+free_count))
    zeros = tuple(range(free[-1]+1, free[-1]+4))
    rows = zero_pad_rows(zeros)
    first = zeros[-1]+1
    end = guard_formula(rows, clauses, range(1, variables+1), guard, zeros[0], first)
    rows.extend((guard, -v, zeros[0]) for v in free)
    fallback = sum(int(a < 0 or b < 0) << (first+j-1) for j, (a, b, _) in enumerate(clauses))
    return PaddedSource(tuple(rows), end-1, free, fallback)


@dataclass(frozen=True)
class RelatedQueries:
    clauses: tuple
    variables: int
    selectors: tuple
    first: tuple
    second: tuple
    offset: int


def nested_branches(predicates):
    """One satisfiable proper old source for a nested chain of two or four 3-SAT predicates."""
    predicates = tuple(proper_rows(rows, None) for rows in predicates)
    if len(predicates) == 2:
        patterns, width, offset = ((1, 0), (0, 1), (0, 0)), 1, 1
    elif len(predicates) == 4:
        patterns, width, offset = ((3, 0), (2, 1), (2, 0), (0, 1), (0, 0)), 2, 0
    else:
        raise ValueError("expected two or four predicates")
    switch = width+1
    zeros = tuple(range(switch+1, switch+4))
    selectors = tuple(range(zeros[-1]+1, zeros[-1]+1+len(patterns)))
    rows = zero_pad_rows(zeros)
    rows.extend((-a, -b, zeros[0]) for a, b in combinations(selectors, 2))
    current = selectors[0]
    fresh = selectors[-1]+1
    for other in selectors[1:]:
        or_gate(rows, current, other, fresh, zeros[0])
        current, fresh = fresh, fresh+1
    rows.append((current, zeros[0], zeros[1]))
    for selector, (word, flip) in zip(selectors, patterns, strict=True):
        for j in range(width):
            site = j+1
            rows.append((-selector, site if word >> j & 1 else -site, zeros[0]))
        rows.append((-selector, switch if flip else -switch, zeros[0]))
    for selector, (clauses, count) in zip(selectors[1:], predicates, strict=True):
        inputs = range(fresh, fresh+count)
        shift = fresh-1
        translated = [tuple(v+shift if v > 0 else v-shift for v in row) for row in clauses]
        fresh = guard_formula(rows, translated, inputs, selector, zeros[0], fresh+count)
    first = tuple(1 << i for i in range(width))
    second = (first[0] ^ (1 << (switch-1)), *first[1:])
    return RelatedQueries(tuple(rows), fresh-1, selectors, first, second, offset)


def universal_pad_test(rows):
    """Test the singleton and unordered-pair sums of the restricted measurement rows."""
    rows = tuple(rows)
    if not rows or any(x < 0 for x in rows):
        raise ValueError("at least one binary row is required")
    columns = (0, *rows)
    if len(set(columns)) != len(columns):
        return False
    seen = set()
    for x, y in combinations(columns, 2):
        pair = x ^ y
        if pair in seen:
            return False
        seen.add(pair)
    return True


def reduce_mod_three(coefficients):
    return {mask: value % 3 for mask, value in coefficients.items() if value % 3}


def residue_indicator(rows, constants, signs, offset, residue):
    """Character coefficients of the indicator of the selected checksum residue, over F3."""
    value = Counter({0: offset-residue})
    for row, bit, sign in zip(rows, constants, signs, strict=True):
        if row < 0 or bit not in (0, 1) or sign not in (1, 2):
            raise ValueError("expected nonzero ternary signs and affine binary measurements")
        value[0] += 2*sign
        value[row] += (2 if bit else -2)*sign
    terms = tuple(reduce_mod_three(value).items())
    indicator = Counter({0: 1-sum(c*c for _, c in terms)})
    for (a, ca), (b, cb) in combinations(terms, 2):
        indicator[a ^ b] -= 2*ca*cb
    return reduce_mod_three(indicator)


def restrict_bit(coefficients, bit, value):
    out = Counter()
    for mask, coefficient in coefficients.items():
        out[mask & ~bit] += -coefficient if value and mask & bit else coefficient
    return reduce_mod_three(out)


def residue_witness(dimension, rows, constants, signs, offset, residue):
    """Return a pad assignment attaining the residue, or None when the Fourier indicator is zero."""
    if dimension < 0 or any(row < 0 or row >= (1 << dimension) for row in rows):
        raise ValueError("a measurement row lies outside the declared dimension")
    coefficients = residue_indicator(rows, constants, signs, offset, residue)
    if not coefficients:
        return None
    word = 0
    for j in range(dimension):
        bit = 1 << j
        zero = restrict_bit(coefficients, bit, 0)
        if zero:
            coefficients = zero
        else:
            coefficients = restrict_bit(coefficients, bit, 1)
            word |= bit
    assert coefficients == {0: 1}
    return word


def affine_categories(n, equations, matrix, signs, offset):
    """Evaluate all reachable trits on an explicit affine system and return actual old witnesses."""
    space = affine_space(n, equations)
    if space is None:
        return {}
    dimension, forms = space
    rows, constants = [], []
    for direction in matrix:
        if not 0 <= direction < (1 << (n+1)):
            raise ValueError("invalid recoded measurement")
        form = direction >> n
        for j, old_form in enumerate(forms):
            if direction >> j & 1:
                form ^= old_form
        rows.append(form >> 1)
        constants.append(form & 1)
    attained = {}
    for goal in range(3):
        seed = residue_witness(dimension, rows, constants, signs, offset, goal)
        if seed is not None:
            point = (seed << 1) | 1
            attained[goal] = sum(((form & point).bit_count() % 2) << j for j, form in enumerate(forms))
    return attained


def equations_from_signed_scopes(clauses, n):
    """Recognize affine local truth tables directly from proper signed ternary clauses."""
    clauses, n = proper_rows(clauses, n)
    forbidden = {}
    for clause in clauses:
        scope = tuple(sorted(map(abs, clause)))
        bad = sum(1 << scope.index(-v) for v in clause if v < 0)
        forbidden.setdefault(scope, set()).add(bad)
    equations = []
    for scope, excluded in forbidden.items():
        allowed = set(range(8))-excluded
        if not allowed:
            return [(0, 1)]
        constants = []
        for mask in range(1, 8):
            values = {(mask & x).bit_count() % 2 for x in allowed}
            if len(values) == 1:
                constants.append((mask, values.pop()))
        if any(all((m & x).bit_count() % 2 == b for m, b in constants) for x in excluded):
            raise ValueError("a signed scope has a nonaffine truth table")
        for mask, bit in constants:
            full = sum(1 << (v-1) for j, v in enumerate(scope) if mask >> j & 1)
            equations.append((full, bit))
    return equations
