"""Use affine pins, aliases and residual rank before measuring Horn deletions.

The budget covers free affine choices plus a measured deletion set.
A sufficient budget is hidden k plus twice the dependence among the
nonlinear parts of distinct scopes. After fixing a cover of all repeated
pairs, hidden k suffices. No branch uses the unobserved generators.
"""
from dataclasses import dataclass
from itertools import combinations

from horn_deletions_on_the_measured_cubic_span import (
    corner_list, deletions, horn_word, vertex_cover,
)
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, combine, derived, recover, values,
)


def checks(n, rows):
    """Pack the monomials occurring in these rows, with affine prefix."""
    slots = {0: 0, **{1 << i: i+1 for i in range(n)}}
    by_scope = {}
    for m, v in rows:
        if not (0 <= m < 1 << n and m.bit_count() <= 3 and v & m == v):
            raise ValueError("malformed corner")
        f = 0
        term = m
        while True:
            if v & term == v:
                f |= 1 << slots.setdefault(term, len(slots))
            if not term:
                break
            term = (term-1) & m
        by_scope.setdefault(m, []).append(f)
    top = lambda r: r >> (n+1)
    rank = len(Span(top(r) for g in by_scope.values() for r in g).basis)
    separate = 0
    affine = []
    for group in by_scope.values():
        separate += len(Span(map(top, group)).basis)
        affine.extend(derived(group, map(top, group)))
    return Span(affine), separate-rank


def simplify(rows, images):
    """Each position maps to 0, 1, a new bit or its complement."""
    out = set()
    for m, v in rows:
        scope = corner = 0
        for i in bits(m):
            a = images[i]
            flag = a >> 1
            value = ((v >> i) ^ a) & 1
            if not flag:
                if value:
                    break
            elif scope & flag:
                if bool(corner & flag) != value:
                    break
            else:
                scope |= flag
                if value:
                    corner |= flag
        else:
            out.add((scope, corner))
    return sorted(out)


def fixing(n, mask, value):
    return [((value >> i) & 1) if mask >> i & 1 else 2 << i for i in range(n)]


@dataclass
class Affine:
    images: list
    count: int
    support: int
    offset: int
    directions: list


def quotient(n, A):
    if not A.residue(1):
        return None
    names, images = {}, []
    for i in range(n):
        rem = A.residue(2 << i)
        high = rem >> 1
        key = 0 if not high else names.setdefault(high, 1 << len(names))
        images.append((key << 1) | (rem & 1))
    residual = Span(combine([1]+images, e) for e in A.basis).basis
    used = 0
    for e in residual:
        used |= e >> 1
    active = list(bits(used))
    M = Span(values(residual, 2 << i) for i in active)
    vec = [1 << i for i in active]
    offset = combine(vec, M.solve(values(residual, 1)))
    directions = [combine(vec, v) for v in M.null]
    assert not values(residual, 1+2*offset)
    return Affine(images, len(names), used, offset, directions)


def solve(n, rows, budget, trace=None):
    """Solve one affine branch or return OPEN if a budget is exceeded."""
    A, defect = checks(n, rows)
    q = quotient(n, A)
    if q is None:
        return "NO", None
    d = len(q.directions)
    if trace is not None:
        trace.update(defect=defect, affine=len(A.basis), classes=q.count,
                     pins=sum(v < 2 for v in q.images),
                     support=q.support.bit_count(), dimension=d)
    if d > budget:
        return "OPEN", None
    folded = simplify(rows, q.images)
    unknown = False
    for code in range(1 << d):
        fixed = q.offset ^ combine(q.directions, code)
        residual = simplify(folded, fixing(q.count, q.support, fixed))
        if any(m & q.support for m, _ in residual):
            raise AssertionError("unremoved affine bit")
        split = deletions(q.count, residual, budget-d)
        if not split:
            unknown = True
            continue
        selected = horn_word(residual, *split)
        if selected is not None:
            z = fixed | (selected & ~q.support)
            word = values(q.images, 1+2*z)
            assert all(word & m != v for m, v in rows)
            return "YES", word
    return ("OPEN" if unknown else "NO"), None


def shared_pairs(n, rows):
    graph, seen = [0]*n, set()
    for m in {m for m, _ in rows}:
        for i, j in combinations(bits(m), 2):
            if (i, j) in seen:
                graph[i] |= 1 << j
                graph[j] |= 1 << i
            seen.add((i, j))
    return graph


def decide(n, rows, budget, overlaps=0, trace=None):
    if min(overlaps, budget) < 0:
        raise ValueError("negative budget")
    if not isinstance(rows, (list, set, tuple)):
        rows = tuple(rows)
    out = solve(n, rows, budget, trace)
    if not overlaps or out[0] != "OPEN":
        return out
    cover = vertex_cover(shared_pairs(n, rows), overlaps)
    if not cover:
        return out
    if trace is not None:
        trace["overlap_cover"] = cover
    unknown = False
    pos = [1 << i for i in bits(cover)]
    for choice in range(1 << len(pos)):
        val = combine(pos, choice)
        smaller = simplify(rows, fixing(n, cover, val))
        ans, word = solve(n, smaller, budget)
        if ans == "OPEN":
            unknown = True
        if ans == "YES":
            w = val | (word & ~cover)
            assert all(w & m != v for m, v in rows)
            return ans, w
    return ("OPEN" if unknown else "NO"), None


def words(readings, k, overlaps=0, log=None):
    for reading in readings:
        chart = reading.chart
        trace = {}
        ans, word = decide(chart.n, corner_list(reading), k, overlaps, trace)
        if log is not None:
            log.append((ans, trace))
        if ans == "YES":
            full = reading.lift(word)
            assert chart.verify(full)
            return ans, full
        if ans == "NO":
            return ans, None
    return "OPEN", None


def public_word(N, rows, k, overlaps=0, log=None):
    return words(presentations(recover(N, rows)), k, overlaps, log)
