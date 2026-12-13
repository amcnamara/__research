"""Read signed interval groups from the largest real-screen total."""
from itertools import chain

from attachment_reads_on_switched_triangles import four_wise_columns
from centered_integer_from_arbitrary_projected_charge_rows import crt, raw_values
from one_weighted_integer_on_numbered_demand_clusters import certify, screen
from rigid_site_groups_from_changes_of_a_real_total import restrict
from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, moments, pin_tests, progressions,
)
from signed_directions_in_several_numbered_field_rows import untyped


def power_masks(n, t):
    """All orientations on every unknown subset of at most t positions."""
    from cyclic_quotient_descent import divide, mul
    from relative_quotient_padding import irreducible
    degree = n.bit_length()+t
    modulus = irreducible(degree)
    for a in range(1 << degree):
        powers = [1]
        for _ in range(n-1):
            powers.append(divide(mul(a, powers[-1]), modulus)[1])
        for seed in range(1 << degree):
            yield tuple(2-4*((seed & v).bit_count() % 2) for v in powers)


def masks(n, exponent):
    """The exponent is fixed. Use at most exponent * log_2(2n) buckets."""
    b = n.bit_length()
    # Cheap trials in increasing seed order before the general construction.
    for seed in range(1 << b):
        yield tuple(2-4*((i & seed).bit_count() % 2) for i in range(n))
    cols = four_wise_columns(n)
    def vectors():
        for seed in range(1 << max(cols).bit_length()):
            yield tuple(2-4*((i & seed).bit_count() % 2) for i in cols)
    yield from vectors()
    if exponent == 0:
        return
    t = 1 << ((exponent*b).bit_length()-1)
    if t >= n:
        for seed in range(1 << n):
            yield tuple(2-4*((seed >> i) & 1) for i in range(n))
        return
    u = t.bit_length()-1
    for a in range(1 << (b+u-1)):
        g = [sum(((((a >> j) & i).bit_count()) % 2) << j for j in range(u))
             for i in range(n)]
        for v in vectors():
            for flip in range(1 << t):
                yield tuple((-x if (flip >> j) & 1 else x) for x, j in zip(v, g))
    # Sparse groups can be much smaller than the hash range.
    yield from power_masks(n, t)


def probe(ids, maximum, stats, exponent=0):
    """Recover every visible signed group. A failure to see one is harmless."""
    left = set(ids)
    found = []
    queries = 0
    def slope(w, i):
        nonlocal queries
        queries += 2
        z = list(w)
        z[i] = 1
        a = maximum(tuple(z))
        z[i] = -1
        return a-maximum(tuple(z))

    for i, key in enumerate(ids):
        if key not in left:
            continue
        for start in masks(len(ids), exponent):
            s = slope(start, i)
            if s == 1:
                continue
            end = tuple(-v for v in start)
            t = slope(end, i)
            if s == t:
                continue
            lo, hi = 0, len(ids)
            while hi-lo > 1:
                h = (lo+hi)//2
                u = slope(end[:h]+start[h:], i)
                if s == u:
                    lo = h
                else:
                    hi, t = h, u
            if lo == i:
                return ()
            a, b = end[:lo]+start[lo:], end[:hi]+start[hi:]
            group = [(key, 1), (ids[lo], int((t-s)*a[lo] > 0))]
            for j, label in enumerate(ids):
                if j in (lo, i):
                    continue
                signs = set()
                for base, value in ((a, s), (b, t)):
                    delta = slope(base[:j]+(-base[j],)+base[j+1:], i)-value
                    if delta:
                        signs.add(int(delta*base[j] > 0))
                if len(signs) > 1:
                    return ()
                if signs:
                    group.append((label, signs.pop()))
            if any(label not in left for label, _ in group):
                return ()
            found.append(tuple(group))
            left.difference_update(label for label, _ in group)
            break
    stats.update(calls=queries, sizes=tuple(len(g) for g in found), missed=len(left))
    return tuple(found)


def proposals(fields, ids, groups):
    """Try each normalization on the restricted row spaces, then verify afresh."""
    rows = {q: restrict(basis, q, groups) for q, basis in fields.items()}
    if any(len(basis) != 1 for basis in rows.values()):
        return
    seen = set()
    for i in ids:
        if any(not basis[0].get((i,), 0) % q for q, basis in rows.items()):
            continue
        coeff = {q: pow(basis[0][i,], -1, q) for q, basis in rows.items()}
        w = tuple(crt(*(rows[q][0].get((j,), 0)*coeff[q] for q in (3,5))) for j in ids)
        if w in seen:
            continue
        seen.add(w)
        residues = certify(fields, ids, w)
        if residues is not None:
            yield w, residues


def trial(tables, length, log, exponent):
    if tables is None:
        return False
    try:
        field = {q: moments(tables, q) for q in (3,5)}
        for ids in chain(untyped(tables), progressions(length)):
            def maximum(w):
                return max(raw_values(tables, length, ids, w), default=0)
            data = {}
            groups = probe(ids, maximum, data, exponent)
            fields = {q: space.on(ids) for q, space in field.items()}
            for result in proposals(fields, ids, groups):
                if not screen(tables, length, ids, result):
                    log.update(tuple=ids, **data)
                    return False
    except EmptyTable:
        return False
    return True


def read(m, s, p, t, stats, *, exponent=0):
    """For each fixed nonnegative exponent. Zero uses the fourth moment only."""
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, marker) in layouts(m, s, p, t):
        two = stats[layout] = {0: {}, 1: {}}
        length = max(max(k) for k in tensor)+1
        live = [b for b in range(2)
                if trial(pin_tests(tensor, marker, b), length, two[b], exponent)]
        if len(live) == 1:
            return live[0]
    return None
