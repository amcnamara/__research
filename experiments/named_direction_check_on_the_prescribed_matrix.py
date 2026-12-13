"""Recognize the specific projection from the canonical rows and marker.

The marker follows the repeated source columns. Unused coordinate zero
is pinned by a unit source row and excluded from all other old rows.
The final padding rows are in cyclic order.
"""
from itertools import combinations

from read_one_integer_from_numbered_syndrome_rows import layouts, moduli
from shared_integer_from_numbered_cubic_tables import EmptyTable, moments, pin_tests
from signed_directions_in_several_numbered_field_rows import verify


def dimensions(real_rows, p, n):
    """A streaming pass over the ordered incidence lists, including the pad."""
    if not 1 <= p < n:
        return None
    seen = bytearray(p)
    amount = 0
    last = None
    for row in real_rows:
        amount += 1
        if len(row) != 3:
            return None
        last = row
        if min(row) < p:
            for i, j in combinations(row, 2):
                if 0 <= i < p and 0 <= j < p and abs(i-j) == 1:
                    seen[max(i, j)] = 1
    if amount != n:
        return None
    f = int(min(last))
    r = seen.find(0, 1)
    if r < 1 or p % r:
        return None
    b = p//r
    q = 4
    while q**6 < b:
        q *= 4
    if q**6 != b:
        return None
    k, rem = divmod(8*f-n, 7*b-8*(b//q))
    d, err = divmod(n-k*b, 8)
    if rem or err or k < 2 or d <= 0 or 128*d > k*b:
        return None
    if k != max(2, (128*d+b-1)//b):
        return None
    return q, k, d


def canonical(m, s, p, t):
    """Deterministically name one chart, without receiving the SAT source."""
    spec = dimensions(m, p, len(s))
    if spec is None or spec[0] < 64:
        return None
    q = spec[0]
    name = (*spec, next(moduli(q)), q//64)
    for layout, data in layouts(m, s, p, t):
        if layout == name:
            return data
    return None


def accepts(m, s, p, t, ids, trial, row, *, partial):
    """Polynomial check of one guessed row on the two actual projections."""
    if (not ids or len(set(ids)) != len(ids) or len(row) != len(ids)
            or not any(row) or trial not in (0, 1)
            or any(v not in (-1, 0, 1) or (not v and not partial) for v in row)):
        return False
    data = canonical(m, s, p, t)
    if data is None:
        return False
    tensor, marker = data
    if min(ids) < 0 or max(ids) > max(max(k) for k in tensor):
        return False
    tables = pin_tests(tensor, marker, trial)
    if tables is None:
        return False
    try:
        system = {q: moments(tables, q).on(ids) for q in (3, 5)}
    except EmptyTable:
        return False
    chosen = [(i, v) for i, v in zip(ids, row, strict=True) if v]
    return verify(system, [i for i, v in chosen], tuple(v for i, v in chosen)) is not None
