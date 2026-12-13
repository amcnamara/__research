"""A single repeated count or a difference test from two normalized rows.

The public calls take candidates in the same order as the earlier cluster
reader. Group sizes and the normalization pivot propose rows only. Membership
and affine offsets always refer to the actual two projected systems.
"""
from itertools import chain

from cluster_counts_before_a_common_signed_row import blocks
from one_weighted_integer_on_numbered_demand_clusters import certify, screen, weighted_offset
from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, gram_screen, moments, pin_tests, progressions,
)
from signed_directions_in_several_numbered_field_rows import untyped


def center(x, q):
    return (x+q//2) % q - q//2


def crt(a, b):
    return center(10*a+6*b, 15)


def restrict_five(fields, ids):
    """Intersect the five-space with tested within-group signed equalities."""
    rows = list(fields[5])
    for g in blocks({3: fields[3]}, ids):
        if len(g) != 120:
            continue
        j = g[0][0]
        if not any(r.get((j,), 0) % 3 for r in fields[3]):
            continue
        for i, b in g[1:]:
            delta = [(r.get((i,), 0)-(2*b-1)*r.get((j,), 0)) % 5 for r in rows]
            k = next((k for k, c in enumerate(delta) if c), None)
            if k is None:
                continue
            scale = pow(delta[k], -1, 5)
            for h, c in enumerate(delta):
                if h != k and c:
                    r = dict(rows[h])
                    for out, a in rows[k].items():
                        r[out] = (r.get(out, 0)-scale*c*a) % 5
                    rows[h] = r
            rows.pop(k)
    return {3: fields[3], 5: rows}


def normalized(fields, ids):
    spaces = restrict_five(fields, ids)
    groups = blocks(spaces, ids)
    odd = [g[0][0] for g in groups if len(g) % 2]
    if len(odd) != 1:
        return None
    j, = odd
    rows = {}
    for q, basis in spaces.items():
        r = next((r for r in basis if r.get((j,), 0) % q), None)
        if r is None:
            return None
        s = pow(r[j,], -1, q)
        rows[q] = tuple(center(s*r.get((i,), 0), q) for i in ids)
    return rows, {i: 2*b-1 for group in groups for i, b in group}


def acquire(fields, ids, *, full):
    out = normalized(fields, ids)
    if out is None:
        return None
    rows, orientations = out
    weights = tuple(crt(a, b) or (15*orientations[i] if full else 0)
                    for i, a, b in zip(ids, rows[3], rows[5], strict=True))
    rhs = certify(fields, ids, weights)
    return (weights, rhs) if rhs is not None else None


def raw_values(tables, n, ids, coeff):
    """Possible signed totals with no complemented offset left over."""
    terms = tuple((i, int(a > 0)) for i, a in zip(ids, coeff, strict=True)
                  for _ in range(abs(a)))
    neg = sum(max(0, -a) for a in coeff)
    if not terms:
        yield 0
        return
    for w in range(len(terms)+1):
        if gram_screen(tables, n+1, {}, total=(terms, w)):
            yield w-neg


def difference_screen(tables, n, fields, ids, options=raw_values):
    """Alternative with multiple real totals. No simultaneous CRT row needed."""
    out = normalized(fields, ids)
    if out is None:
        return True
    rows, _ = out
    r = {}
    for q, c in rows.items():
        off = weighted_offset(fields[q], ids, c, q)
        if off is None:
            return True
        r[q] = (off-sum(max(0, -a) for a in c)) % q
    a = [x for x in options(tables, n, ids, rows[3]) if x % 3 == r[3]]
    b = [x for x in options(tables, n, ids, rows[5]) if x % 5 == r[5]]
    diff = tuple(x-y for x, y in zip(rows[3], rows[5], strict=True))
    d = set(options(tables, n, ids, diff))
    return any(x-y in d for x in a for y in b)


def trial(tables, length, *, full, difference, stats):
    if tables is None:
        return False
    try:
        spaces = {q: moments(tables, q) for q in (3, 5)}
        for ids in chain(untyped(tables), progressions(length)):
            fields = {q: p.on(ids) for q, p in spaces.items()}
            if difference:
                passed = difference_screen(tables, length, fields, ids)
            else:
                answer = acquire(fields, ids, full=full)
                passed = answer is None or screen(tables, length, ids, answer)
            if not passed:
                stats['rejected'] = ids
                return False
    except EmptyTable:
        return False
    return True


def read(m, s, p, t, stats, *, full=False, difference=False):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, marker) in layouts(m, s, p, t):
        two = stats[layout] = {0: {}, 1: {}}
        n = max(max(k) for k in tensor)+1
        alive = [b for b in (0, 1)
                 if trial(pin_tests(tensor, marker, b), n, full=full,
                          difference=difference, stats=two[b])]
        if len(alive) == 1:
            return alive[0]
    return None
