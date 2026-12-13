"""Find the signed direction from relative coefficients, with final row tests."""
from collections import defaultdict
from itertools import chain

from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, Space, moments, pin_tests, progressions, settle,
)
from shuffled_diagonal_supports_of_shared_demands import candidates as untyped


def signed_offset(rows, ids, signs, q):
    """Reduce the requested coefficient row, keeping the affine constant."""
    assert len(ids) == len(set(ids)) == len(signs) and all(s in (-1, 1) for s in signs)
    span = Space(q)
    for row in rows:
        span.add(row)
    v = {(i,): s % q for i, s in zip(ids, signs)}
    for pivot in sorted(span.rows, key=span.order, reverse=True):
        c = v.get(pivot, 0)
        if c:
            for j, a in span.rows[pivot].items():
                v[j] = (v.get(j, 0)-c*a) % q
    if any(a for j, a in v.items() if j):
        return None
    # v has become the value of the linear expression on this affine flat.
    return (v.get((), 0)+signs.count(-1)) % q


def verify(projected, ids, signs):
    result = {}
    for q, rows in projected.items():
        r = signed_offset(rows, ids, signs, q)
        if r is None:
            return None
        result[q] = tuple(signs), r
    return result


def propagate(projected, ids, stats):
    """Equal and opposite nonzero columns in either field give signed edges."""
    assert ids and len(set(ids)) == len(ids) and set(projected) == {3, 5}
    graph = defaultdict(list)
    for q, rows in projected.items():
        seen = {}
        for i in ids:
            v = tuple(r.get((i,), 0) % q for r in rows)
            if not any(v):
                stats['reason'] = 'zero column'
                return None
            inv = tuple(-x % q for x in v)
            key, a = (v, 1) if v < inv else (inv, -1)
            if key in seen:
                j, b = seen[key]
                graph[i].append((j, a*b))
                graph[j].append((i, a*b))
            else:
                seen[key] = i, a
        stats[q] = len(rows), len(seen)
    signs = {ids[0]: 1}
    queue = [ids[0]]
    for i in queue:
        for j, s in graph[i]:
            if j not in signs:
                signs[j] = signs[i]*s
                queue.append(j)
            if signs[j] != signs[i]*s:
                stats['reason'] = 'inconsistent cycle'
                return None
    if len(signs) != len(ids):
        stats['reason'] = 'disconnected'
        return None
    verified = verify(projected, ids, tuple(signs[i] for i in ids))
    if verified is None:
        stats['reason'] = 'not in the row space'
    return verified


def joint(fields, ids, stats):
    return propagate({q: space.on(ids) for q, space in fields.items()}, ids, stats)


def trial(tables, length, stats, candidates=None):
    if tables is None:
        return False
    try:
        fields = {q: moments(tables, q) for q in (3, 5)}
        if candidates is None:
            candidates = chain(untyped(tables), progressions(length))
        for support in candidates:
            ids = tuple(support)
            if not ids or min(ids) < 0 or max(ids) >= length:
                raise ValueError('bad support')
            row = joint(fields, ids, stats)
            if row is not None and not settle(tables, length, ids, row, stats):
                return False
    except EmptyTable:
        return False
    return True


def read_projection(tensor, marker, stats):
    length = max(max(m) for m in tensor)+1
    live = []
    for b in (0, 1):
        stats[b] = {}
        if trial(pin_tests(tensor, marker, b), length, stats[b]):
            live.append(b)
    return live[0] if len(live) == 1 else None


def read(m, s, p, t, stats):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, data in layouts(m, s, p, t):
        log = stats[layout] = {}
        answer = read_projection(*data, log)
        if answer is not None:
            return answer
    return None
