"""List coefficient polynomials directly from rational point scores."""

from fractions import Fraction
from math import ceil

from check_the_soft_list_at_the_public_chain_threshold import factored_interpolation
from weak_literal_advice import Field, interpolate, polynomial_roots


def coefficients(values, q):
    """Normalized absolute Walsh scores at every argument and symbol."""
    mu = sum(values, Fraction(0))/(q*q)
    rows = []
    for i in range(0, len(values), q):
        row = [x-mu for x in values[i:i+q]]
        length = 1
        while length < q:
            for j in range(0, q, 2*length):
                for k in range(j, j+length):
                    a, b = row[k], row[k+length]
                    row[k], row[k+length] = a+b, a-b
            length *= 2
        rows.append([abs(a)/q for a in row])
    assert sum(x*x for row in rows for x in row) == sum((x-mu)**2 for x in values)/q
    return rows


def priced(scores, weight, rho):
    q = len(scores)
    scale = 1
    while scale <= q:
        d = ceil(q*(scale*rho-2))-1
        if d >= 0:
            rows = [{y: r for y, c in enumerate(row) if (r := int(scale*c)-1) > 0} for row in scores]
            cost = sum(r*(r+1)//2 for row in rows for r in row.values())
            s = d//weight
            if (s+1)*(2*d+2-weight*s) > 2*cost:
                return rows, d
        scale *= 2
    raise AssertionError("centered interpolation budget")


def direct_list(code, values, rho):
    """All binary messages with mean absolute centered coefficient at least rho."""
    q = code.q
    k = code.length
    if not (2 <= k and 64*k <= q and isinstance(rho, Fraction) and 0 < rho <= 1 and 4*q*rho**2 >= k):
        raise ValueError("need 2 <= L <= q/64 and 4 q rho^2 >= L")
    if len(values) != q*q or any(not isinstance(a, (int, Fraction)) or not 0 <= a <= 1 for a in values):
        raise ValueError("supply q^2 rational entries in [0,1]")
    if min(values) == max(values):
        return ()
    scores = coefficients([Fraction(x) for x in values], q)
    if sum(map(max, scores)) < q*rho:
        return ()
    rows, d = priced(scores, k-1, rho)
    field = Field(q ^ code.mul[2][q//2])
    assert field.table == code.mul
    degree, h = factored_interpolation(rows, k, field)
    if degree > d:
        degree, h = interpolate(rows, k, field)
    assert degree <= d
    return tuple(v for v in sorted(polynomial_roots(h, k, field)) if max(v) <= 1 and
                 sum(row[y] for row, y in zip(scores, code.evaluate(v))) >= rho*q)


def score_tables(field, line_score, axes=19, slots=649):
    """Average all ordered slot incidences. Intended for miniature field tests."""
    from itertools import product
    if axes < 1 or not 1 <= slots <= field.q:
        raise ValueError("line shape")
    points = tuple(product(range(field.q), repeat=2*axes+1))
    f = dict.fromkeys(points, Fraction(0))
    for a, b in product(points, repeat=2):
        z = line_score(a, b)
        if not isinstance(z, (int, Fraction)) or not 0 <= z <= 1:
            raise ValueError("score")
        for p in field.sample(a, b, slots):
            f[p] += z
    return tuple(f[x]/(slots*len(points)) for x in points)


def candidate_list(code, point_scores, rho):
    """Enumerate, without using an assignment or its support. Validate every output separately."""
    from reading_a_public_pair_from_counts_on_incident_lines import fibers
    seen = set()
    for _, _, _, values in fibers(code.q, point_scores):
        for word in direct_list(code, values, rho):
            if word not in seen:
                seen.add(word)
                yield word
