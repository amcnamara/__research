"""Original source-gap decisions on the affine fiber of signed five-row packets."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F

from affine_product_side_search import solve_rows
from conditional_implication_moments import solve_gf2
from equality_sign_queries import rank
from integer_loss_moment_witness import integer_certificate, scaled_expectation
from parity_scores_at_five_row_junctions import with_native_scale
from tilted_moments_on_affine_source_fibers import negative_direction, score, tilt_matrix, walsh_moments


def parity(mask):
    return mask.bit_count() % 2


@dataclass
class AffineResidual:
    origin: int
    directions: tuple
    table: dict
    local_ranks: tuple

    @classmethod
    def from_source(cls, source):
        result = solve_rows(source.equations, len(source.names))
        if result is None:
            return None
        origin, basis = result
        directions = tuple(d for d in basis if d)
        forms = {v: (sum(((d >> i) & 1) << j for j, d in enumerate(directions)),
                     (origin >> i) & 1) for i, v in enumerate(source.names)}
        table, ranks = Counter(), []
        for clause in source.ordinary:
            expansion = [(0, 1)]
            local = []
            for literal in clause:
                form, offset = forms[abs(literal)]
                local.append(form)
                sign = -1 if offset ^ (literal < 0) else 1
                expansion += [(h ^ form, sign*c) for h, c in expansion]
            ranks.append(rank(local))
            for h, c in expansion:
                table[h] += c
        return cls(origin, directions, {h: c for h, c in table.items() if c}, tuple(ranks))

    def lift(self, free):
        word = self.origin
        for i, direction in enumerate(self.directions):
            if free >> i & 1:
                word ^= direction
        return word


def scaled_loss(table, word):
    return sum(-c if parity(h & word) else c for h, c in table.items())


def pin(table, h, bit):
    """Substitute the highest variable of h using h.z=bit."""
    pivot = 1 << (h.bit_length()-1)
    merged = Counter()
    for g, c in table.items():
        if g & pivot:
            merged[g ^ h] += -c if bit else c
        else:
            merged[g] += c
    return {g: c for g, c in merged.items() if c}


def unpin(word, h, bit):
    return word ^ (1 << (h.bit_length()-1)) if parity(word & h) != bit else word


def finish_by_mean(table):
    pins = []
    while any(table):
        h = next(h for h in table if h)
        bit = int(table[h] > 0)
        pins.append((h, bit))
        table = pin(table, h, bit)
    word = 0
    for h, bit in reversed(pins):
        word = unpin(word, h, bit)
    return word


def independent_pins(table):
    """Find basis characters whose span supports only their individual weights."""
    basis = []
    pivots = {}
    extra = []
    for h in table:
        if not h:
            continue
        reduced, expression = h, 0
        while reduced:
            top = reduced.bit_length()-1
            if top not in pivots:
                pivots[top] = (reduced, expression ^ (1 << len(basis)))
                basis.append(h)
                break
            row, coords = pivots[top]
            reduced ^= row
            expression ^= coords
        if not reduced:
            extra.append(expression)
    graph = {i: set() for i in range(len(basis))}
    for expr in extra:
        first = expr & -expr
        tail = expr ^ first
        i, j = first.bit_length()-1, (tail & -tail).bit_length()-1
        graph[i].add(j)
        graph[j].add(i)
    chosen = []
    while graph:
        i = min(graph, key=lambda v: (len(graph[v]), -abs(table[basis[v]]), v))
        chosen.append(basis[i])
        removed = graph[i] | {i}
        for v in removed:
            del graph[v]
        for neighbors in graph.values():
            neighbors.difference_update(removed)
    return basis, chosen


def _extract_negative_score(table, clauses, value, evaluate):
    """Fix free coordinates while keeping the conditional polynomial score negative."""
    original = table
    free = 0
    for i in range(max(table, default=0).bit_length()):
        if 4*table.get(0, 0) < 3*clauses:
            free |= finish_by_mean(table)
            break
        bit = 1 << i
        if not any(h & bit for h in table):
            continue
        zero = pin(table, bit, 0)
        left = evaluate(zero)
        if left <= value:
            table, value = zero, left
        else:
            table, value = pin(table, bit, 1), 2*value-left
            free |= bit
    assert 4*scaled_loss(original,free) < 3*clauses
    return free


def tilt_free_word(table, clauses):
    """Return free coordinates certified by the strict quadratic tilt, or None."""
    matrix = tilt_matrix(table, clauses)
    tilt = negative_direction(matrix)
    if tilt is None:
        return None
    return _extract_negative_score(table, clauses, score(matrix, tilt),
                                   lambda restricted: score(tilt_matrix(restricted, clauses), tilt))


def discrete_free_word(table, e, clauses):
    """Return a passing fiber word when its first three loss moments exclude every failing law."""
    moments = walsh_moments(table)
    threshold = (3*clauses + 31) // 32
    polynomial = integer_certificate(moments, e, threshold)
    if polynomial is None:
        return None
    return _extract_negative_score(table, clauses, scaled_expectation(polynomial, moments),
                                   lambda restricted: scaled_expectation(polynomial, walsh_moments(restricted)))


def tilt_witness(source):
    """Return a verified compact named word below 3s/32, or None if this test has no witness."""
    fiber = AffineResidual.from_source(source)
    if fiber is None:
        return None
    clauses = 4*len(source.equations)+len(source.ordinary)
    free = tilt_free_word(fiber.table, clauses)
    if free is None:
        return None
    word = fiber.lift(free)
    assert all(parity(word & row) == rhs for row, rhs in source.equations)
    bits = {v: (word >> i) & 1 for i, v in enumerate(source.names)}
    failed = sum(not any(bits[abs(v)] ^ (v < 0) for v in clause) for clause in source.ordinary)
    if 32*failed >= 3*clauses:
        raise ArithmeticError("the extracted source word did not pass the original gap")
    return word


def under_threshold(table, s, *, try_tilt=True, ordinary_count=None):
    """Return a free word of scaled loss < 3s/4, or None if none exists.

    A supplied ordinary clause count certifies the integer support of the loss
    and enables the discrete moment test before branching.
    The search depth is at most max(0, floor(E[8V]-3s/4)+1). Each child pins
    a favorable independent character and lowers the exact mean by at least one.
    """
    target = 3*s
    if 4*table.get(0, 0) < target:
        return finish_by_mean(table)
    basis, chosen = independent_pins(table)
    if not basis:
        return None
    largest = max((h for h in table if h), key=lambda h: abs(table[h]))
    if abs(table[largest]) > sum(abs(table[h]) for h in chosen):
        chosen = [largest]
    # Simultaneous favorable pins leave every unchosen character mean zero.
    good = [(h, int(table[h] > 0)) for h in chosen]
    if 4*(table.get(0, 0)-sum(abs(table[h]) for h in chosen)) < target:
        return complete_pins(table, good)
    if try_tilt:
        tilted = (tilt_free_word(table, s) if ordinary_count is None
                  else discrete_free_word(table, ordinary_count, s))
        if tilted is not None:
            return tilted
    # The unfavorable basis assignment fixes every character value. Any
    # other successful assignment must enter at least one favorable child.
    bad = solve_gf2((h, int(table[h] < 0)) for h in basis)
    if 4*scaled_loss(table, bad) < target:
        return bad
    for h in basis:
        bit = int(table[h] > 0)
        child = under_threshold(pin(table, h, bit), s, try_tilt=False)
        if child is not None:
            return unpin(child, h, bit)
    return None


def complete_pins(table, constraints):
    """Condition on independent parities, then construct a word at or below the mean."""
    reduced = list(constraints)
    pins = []
    while reduced:
        h, bit = reduced.pop()
        pins.append((h, bit))
        pivot = 1 << (h.bit_length()-1)
        table = pin(table, h, bit)
        reduced = [(g ^ h, b ^ bit) if g & pivot else (g, b) for g, b in reduced]
    word = finish_by_mean(table)
    for h, bit in reversed(pins):
        word = unpin(word, h, bit)
    return word


def original_promise_score(source, decorated):
    """Return a passing source word on YES and a complete log-partition enclosure."""
    m, e = len(source.equations), len(source.ordinary)
    s, n = 4*m+e, len(source.names)
    if not s:
        raise ValueError("expected a nonempty source")
    fiber = AffineResidual.from_source(source)
    free = None if fiber is None else under_threshold(fiber.table, s, ordinary_count=e)
    if free is not None:
        word = fiber.lift(free)
        lo, hi = 0, n+3*e
    else:
        word = None
        lo = n-F(253, 2)*m-32*e
        hi = n+3*e-F(189, 8)*s
    return word, with_native_scale(lo, hi, m, e, decorated)
