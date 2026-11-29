"""Typical projective scores of bounded-width formulas and explicit ternary path padding."""

from functools import lru_cache

from pinned_gate_sign_cnf import zero_pad_rows
from product_witness_field_queries import correct_padded_parity


def score_with_error(field, rows, weights, error_bits):
    """Deterministic score with error at most 2^-error_bits on independent uniform activities."""
    if type(error_bits) is not int or error_bits < 1:
        raise ValueError("expected a positive number of accuracy bits")
    if any(len(row) > 3 or len(set(map(abs, row))) != len(row)
           or any(not 1 <= abs(v) <= len(weights) for v in row) for row in rows):
        raise ValueError("expected clauses of width at most three with distinct named bits")
    return _score(field, rows, weights, error_bits)


def _score(field, rows, weights, error_bits):
    if any(not row for row in rows):
        return 0
    width = max(map(len, rows), default=0)
    if width <= 1:
        literals = {row[0] for row in rows}
        score = 1
        for v, (zero, one) in enumerate(weights, 1):
            # Sum exactly the contributions allowed by the two possible units.
            factor = (zero if v not in literals else 0) ^ (one if -v not in literals else 0)
            score = field.table[score][factor]
        return score

    colors = field.q+1
    graded_denominator = 12*colors**2 if width == 2 else 224*colors**3
    if len(weights) >= min(5*colors**6, graded_denominator)*error_bits:
        return 0
    covered = set()
    matching_size = 0
    for row in rows:
        names = set(map(abs, row))
        if covered.isdisjoint(names):
            covered.update(names)
            matching_size += 1
    if matching_size >= colors**width*error_bits:
        return 0

    cover = sorted(covered)
    remaining = [v for v in range(1, len(weights)+1) if v not in covered]
    renumber = {v: i for i, v in enumerate(remaining, 1)}
    residual_weights = [weights[v-1] for v in remaining]
    answer = 0
    for word in range(1 << len(cover)):
        selected = {v if word >> i & 1 else -v for i, v in enumerate(cover)}
        scale = 1
        for v in selected:
            scale = field.table[scale][weights[abs(v)-1][int(v > 0)]]
        if not scale:
            continue
        residual = [tuple(renumber[abs(v)]*(1 if v > 0 else -1) for v in row if abs(v) not in covered)
                    for row in rows if selected.isdisjoint(row)]
        value = _score(field, residual, residual_weights, error_bits+len(cover))
        answer ^= field.table[scale][value]
    return answer


def bounded_occurrence_core(rows, sites):
    """Parsimonious connected proper print, using at most eight rows per variable."""
    if sites < 1:
        raise ValueError("expected at least one named bit")
    next_name = 0
    occurrences = [[] for _ in range(sites)]
    printed = []
    for row in rows:
        if len(row) != 3 or len({abs(v) for v in row}) != 3 or any(not 1 <= abs(v) <= sites for v in row):
            raise ValueError("expected proper ternary clauses on the given names")
        copies = []
        for v in row:
            next_name += 1
            occurrences[abs(v)-1].append(next_name)
            copies.append(next_name if v > 0 else -next_name)
        printed.append(tuple(copies))
    # An unused bit is still a named Boolean choice.
    for copies in occurrences:
        if not copies:
            next_name += 1
            copies.append(next_name)

    def fresh_zero():
        nonlocal next_name
        zeros = tuple(range(next_name+1, next_name+4))
        next_name += 3
        printed.extend(zero_pad_rows(zeros))
        return zeros[0]

    for copies in occurrences:
        if len(copies) >= 2:
            for left, right in zip(copies, copies[1:]+copies[:1]):
                pad = fresh_zero()
                printed.append((-left, right, pad))
    for left, right in zip(occurrences, occurrences[1:]):
        pad = fresh_zero()
        printed.append((left[0], -pad, right[0]))
    return tuple(printed), next_name, occurrences[0][0]


def ternary_padded_formula(core, sites, total, join):
    """Append the consecutive NAE path and one tautological cross-edge through a zero pad."""
    if not 1 <= join <= sites or total < sites+6:
        raise ValueError("need a core join and at least three path bits and three pads")
    last = total-3
    rows = list(core)
    for i in range(sites+1, last-1):
        row = (i, i+1, i+2)
        rows.append(row)
        rows.append(tuple(-v for v in row))
    pads = tuple(range(last+1, total+1))
    rows.extend(zero_pad_rows(pads))
    rows.append((join, -pads[0], sites+1))
    return tuple(rows)


def path_transfer(field, state, point):
    a, b, c, d = state
    zero, one = point
    table = field.table
    return table[zero][c], table[one][a ^ c], table[zero][b ^ d], table[one][b]


def ternary_padding_score(field, weights):
    if len(weights) < 6:
        raise ValueError("missing a ternary path or its three pads")
    left, right = weights[:2]
    state = tuple(field.table[a][b] for a in left for b in right)
    for point in weights[2:-3]:
        state = path_transfer(field, state, point)
    a, b, c, d = state
    value = a ^ b ^ c ^ d
    for zero, _ in weights[-3:]:
        value = field.table[value][zero]
    return value


def span(words):
    result = {0}
    for word in words:
        result |= {other ^ word for other in result}
    return frozenset(result)


def transpose_zero(mask):
    return (4 if mask & 1 else 0) ^ (10 if mask & 4 else 0)


def transpose_one(mask):
    return (5 if mask & 2 else 0) ^ (2 if mask & 8 else 0)


def predecessor_bounds(normals):
    """Each (space, power) bounds one previous live event charged K^(-power)."""
    zero_part = span(transpose_zero(v) for v in normals)
    one_part = span(transpose_one(v) for v in normals)
    joint = span(zero_part | one_part)
    pure = span([transpose_zero(v) for v in normals if v & 10 == 0]+
                [transpose_one(v) for v in normals if v & 5 == 0])
    bounds = []
    if len(joint) < 16:
        bounds.append((joint, 0))
    if len(zero_part) < 4:
        bounds.append((zero_part, 1))
    if len(one_part) < 4:
        bounds.append((one_part, 1))
    if len(pure) < len(normals):
        bounds.append((pure, 1))
    return bounds


@lru_cache(None)
def live_bound_polynomial(normals, steps):
    """Nonnegative coefficients for a bound in powers of 1/(q+1), uniform in the start."""
    if len(normals) == 16:
        return ()
    if steps == 0 or len(normals) == 1:
        return (1,)
    counts = [0]*(steps+1)
    for prior, charge in predecessor_bounds(normals):
        for power, value in enumerate(live_bound_polynomial(prior, steps-1)):
            counts[charge+power] += value
    return tuple(counts)


def parity_from_ternary_scores(field, core, sites, total, join, evaluator, rng):
    """Decode a supplied connected core's parity using the three-site path preservation bound."""
    if field.q < 256*(sites+1) or field.q**3 < 16384*total:
        raise ValueError("field too small for the ternary padding guarantee")
    printed = ternary_padded_formula(core, sites, total, join)
    return correct_padded_parity(field, printed, sites, total, ternary_padding_score, evaluator, rng)
