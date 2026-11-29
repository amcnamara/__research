"""Signed phase products, a uniform cubic residual bound and cyclic best-response menus."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import ceil, isqrt, lcm, prod

from beating_random_on_latin_clauses import Group, SIGNS, minimize, terms


def preferred(corners):
    return tuple(-prod(f) for f in corners)


def phase_values(phase):
    a, b, c = phase
    d = len(a)
    return tuple(a[i]*b[j]*c[(i+j) % d] for i, j in product(range(d), repeat=2))


def pointed_sources(clauses):
    """Recover the indexed cyclic table from the registered order of original clauses."""
    d = isqrt(len(clauses))
    if not d or d*d != len(clauses):
        raise ValueError("the old source must be a nonempty square table")
    names = [[None]*d for _ in range(3)]
    corners = []
    for (i, j), row in zip(product(range(d), repeat=2), clauses, strict=True):
        for shore, (pos, v) in enumerate(zip((i, j, (i+j) % d), row, strict=True)):
            if names[shore][pos] not in (None, abs(v)):
                raise ValueError("inconsistent indexed cyclic scopes")
            names[shore][pos] = abs(v)
        corners.append(tuple(-1 if v > 0 else 1 for v in row))
    if len({v for part in names for v in part}) != 3*d:
        raise ValueError("the three indexed shores must be disjoint")
    return names, tuple(corners)


def sign(value):
    return 1 if value >= 0 else -1


def adjacent_phases(table):
    """Infer the two sets of adjacent differences, testing both possible initial signs."""
    d = isqrt(len(table))
    rows = [table[i*d:(i+1)*d] for i in range(d)]
    t = [[rows[i][j]*rows[(i+1) % d][(j-1) % d] for j in range(d)] for i in range(d)]
    da = [sign(sum(x*y for x, y in zip(row, t[0]))) for row in t]
    db = [sign(sum(row[j]*row[0] for row in t)) for j in range(d)]
    phases = []
    for start_a, start_b in product(SIGNS, repeat=2):
        a, b = [1], [1]
        for i in range(1, d):
            a.append(a[-1]*start_a*da[i-1])
            b.append(b[-1]*start_b*db[i])
        if a[-1]*start_a*da[-1] != 1 or b[-1]*start_b*db[0] != 1:
            continue
        c = tuple(sign(sum(rows[i][(k-i) % d]*a[i]*b[(k-i) % d] for i in range(d)))
                  for k in range(d))
        phases.append((tuple(a), tuple(b), c))
    return tuple(phases)


def row_class_model(table, limit=2):
    d = isqrt(len(table))
    rows = tuple(table[i*d:(i+1)*d] for i in range(d))
    unique = tuple(dict.fromkeys(rows))
    if len(unique) > limit:
        return None
    one = (1,)*d
    model = []
    for row in unique:
        indicator = tuple(1 if other == row else -1 for other in rows)
        model.extend(((Fraction(1, 2), (one, row, one)), (Fraction(1, 2), (indicator, row, one))))
    return tuple(model)


def operator_bound(matrix):
    """An integer upper bound within a factor sqrt(2) and one unit of the spectral norm."""
    d = len(matrix)
    gram = [[sum(a*b for a, b in zip(left, right)) for right in matrix] for left in matrix]
    power, square_roots = 1, 1
    while power < (d-1).bit_length():
        gram = [[sum(a*b for a, b in zip(left, right)) for right in gram] for left in gram]
        power *= 2
        square_roots += 1
    upper = sum(gram[i][i] for i in range(d))
    for _ in range(square_roots):
        root = isqrt(upper)
        upper = root + int(root*root < upper)
    return upper


def residual_squared(table, model):
    d = isqrt(len(table))
    scale = lcm(*(c.denominator for c, _ in model))
    residual = [scale*v for v in table]
    for coefficient, phase in model:
        multiple = int(scale*coefficient)
        for j, v in enumerate(phase_values(phase)):
            residual[j] -= multiple*v
    if not any(residual):
        return Fraction()
    total = Fraction(sum(v*v for v in residual), scale*scale*d**3)
    for h in range(1, d//2+1):
        mat = [[residual[i*d+j]*residual[((i+h) % d)*d+(j-h) % d] for j in range(d)]
               for i in range(d)]
        total += Fraction((1 if 2*h == d else 2)*operator_bound(mat), d*d*scale*scale)
    return min(total, Fraction(sum(map(abs, residual)), d*d*scale)**2)


def trig_thresholds(d):
    """Level sets of every cyclic cosine and sine, using only exact integer ordering."""
    masks = set()
    for frequency in range(d):
        for shift in (0, d):
            angles = [(4*frequency*i-shift) % (4*d) for i in range(d)]
            distances = [min(x, 4*d-x) for x in angles]
            for cutoff in {-1, *distances}:
                masks.add(tuple(1 if x <= cutoff else -1 for x in distances))
    return masks


def field_atoms(pair_tables, phases, shore, d):
    vectors = {tuple(col) for mat in pair_tables for col in zip(*mat)}
    if phases:
        masks = trig_thresholds(d)
        for coefficient, phase in phases:
            if coefficient:
                vectors.update(tuple(v*w for v, w in zip(mask, phase[shore])) for mask in masks)
    return tuple(sorted({(0,)*d} | vectors | {tuple(-x for x in v) for v in vectors}))


def responses(center, atoms, weight, samples, use_exact):
    d = len(center)
    if use_exact and d <= samples:
        return product(SIGNS, repeat=d)
    words = set()
    for chosen in combinations_with_replacement(atoms, samples):
        totals = map(sum, zip(*chosen))
        words.add(tuple(minimize(samples*h+d*weight*v) for h, v in zip(center, totals)))
    return words


def best_last(cells, a, b):
    costs = [[0, 0] for _ in a]
    for (i, j, k), (u, v, w) in cells:
        if a[i] == u and b[j] == v:
            costs[k][int(w > 0)] += 1
    c = tuple(1 if pos <= neg else -1 for neg, pos in costs)
    return sum(min(pair) for pair in costs), (tuple(a), tuple(b), c)


def sampled_model(corners, model, samples, *, use_exact=True):
    """Optimize from the two empirical field menus and score the actual third response."""
    d = isqrt(len(corners))
    h, pair, cells = terms(Group((d,)), corners)
    size = ceil(2*sum(abs(c) for c, _ in model))
    a_atoms = field_atoms((pair[0,1], pair[0,2]), model, 0, d)
    b_atoms = field_atoms((pair[1,2],), model, 1, d)
    best = None
    for a in responses(h[0], a_atoms, 2+size, samples, use_exact):
        center = [h[1][j]+sum(a[i]*pair[0,1][i][j] for i in range(d)) for j in range(d)]
        for b in responses(center, b_atoms, 1+size, samples, use_exact):
            candidate = best_last(cells, a, b)
            if best is None or candidate[0] < best[0]:
                best = candidate
                if best[0] == 0:
                    return best
    return best


def accessible_models(table):
    yield ()
    d = isqrt(len(table))
    for phase in adjacent_phases(table):
        weight = Fraction(sum(a*b for a, b in zip(table, phase_values(phase))), d*d)
        yield ((weight, phase),)
    row_model = row_class_model(table)
    if row_model is not None:
        yield row_model


def sqrt_upper(value, denominator):
    n = ceil(value*denominator**2)
    root = isqrt(n)
    return Fraction(root+int(root*root < n), denominator)


def solve(corners, epsilon=Fraction(1, 1<<18), extra_models=()):
    """Return a literal word and certified old loss interval, or None if no bound qualifies."""
    table = preferred(corners)
    d = isqrt(len(table))
    h, pair, cells = terms(Group((d,)), corners)
    best = best_last(cells, (1,)*d, (1,)*d)
    unary = (sum(abs(v) for shore in h for v in shore)
             +d*sum(operator_bound(mat) for mat in pair.values()))
    for model in (*accessible_models(table), *extra_models):
        for _, (a, b, _) in model:
            for u, v in product(SIGNS, repeat=2):
                candidate = best_last(cells, tuple(u*x for x in a), tuple(v*x for x in b))
                best = min(best, candidate)
        if not best[0]:
            return 0, 0, best[1]
        bound = residual_squared(table, model)
        beta = sqrt_upper(bound, ceil(16/epsilon))
        magnitude = sum(abs(weight) for weight, _ in model)
        lo = max(0, ceil((d*d*(1-min(1, magnitude+beta))-unary)/Fraction(8)))
        if best[0]-lo <= epsilon*d*d:
            return lo, best[0], best[1]
        if bound <= epsilon**2:
            weights = 3 + 2*ceil(2*magnitude)
            root = ceil(weights/(2*epsilon))
            value, word = sampled_model(corners, model, root**2)
            loss_error = Fraction(weights, 4*root)+epsilon/4
            return max(lo, ceil(value-loss_error*d*d)), value, word
    return None


def estimate_numbered_table(parities, epsilon=Fraction(1, 1<<18)):
    """Compute a certified unpinned estimate and scored old word from the registered print."""
    from positive_wire_contraction_for_the_robust_row_mean import recover_source, row_estimate

    if not 0 < epsilon <= Fraction(1, 1<<18):
        raise ValueError("physical calibration needs old loss error at most 2^-18")
    clauses, gates, rows = recover_source(parities)
    names, corners = pointed_sources(clauses)
    solved = solve(corners, epsilon)
    if solved is None:
        return None
    lo, hi, spins = solved
    word = {v: int(s > 0) for shore, values in zip(names, spins) for v, s in zip(shore, values)}
    actual = sum(not any(word[abs(v)] ^ (v < 0) for v in clause) for clause in clauses)
    if actual != hi:
        raise ArithmeticError("the returned word failed its literal score")
    minimum_mean = Fraction(4*gates+2*lo, rows)
    midpoint, correction = row_estimate(len(clauses), gates, rows, hi)
    maximum_mean = midpoint+correction
    return (minimum_mean+maximum_mean)/2, (maximum_mean-minimum_mean)/2, clauses, word
