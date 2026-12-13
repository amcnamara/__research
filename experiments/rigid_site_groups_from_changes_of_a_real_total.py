"""Detect rigid signed groups from scalar integer maxima before modular tests."""
from itertools import chain

from centered_integer_from_arbitrary_projected_charge_rows import raw_values
from one_weighted_integer_on_numbered_demand_clusters import certify, screen
from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, moments, pin_tests, progressions,
)
from signed_directions_in_several_numbered_field_rows import untyped


def probe_groups(ids, maximum, stats):
    """Return groups of (label, polarity) pairs without a known size."""
    remaining = set(ids)
    recovered = []
    calls = 0

    def slope(w, i):
        nonlocal calls
        calls += 2
        w[i] = 1
        a = maximum(tuple(w))
        w[i] = -1
        b = maximum(tuple(w))
        return a-b

    for i, site in enumerate(ids):
        if site not in remaining:
            continue
        weights = [2]*len(ids)
        s = slope(weights, i)
        for j in range(len(ids)):
            if j == i:
                continue
            weights[j] = -2
            t = slope(weights, i)
            if abs(t-s) == 2:
                # j changed from +2 to -2, so a positive jump indicates
                # equal hidden polarity. One of the endpoints is enough
                # for each other partner, but use both without knowing which.
                group = [(site, 1), (ids[j], int(t > s))]
                for k, label in enumerate(ids):
                    if k == i or k == j:
                        continue
                    signs = set()
                    for entry, base in ((2, s), (-2, t)):
                        weights[j] = entry
                        weights[k] *= -1
                        change = slope(weights, i)-base
                        weights[k] *= -1
                        if abs(change) == 2:
                            signs.add(int(change*weights[k] > 0))
                    if len(signs) > 1:
                        return ()
                    if signs:
                        group.append((label, signs.pop()))
                if any(label not in remaining for label, _ in group):
                    return ()
                recovered.append(tuple(group))
                remaining.difference_update(x for x, _ in group)
                break
            s = t
    stats.update(calls=calls, sizes=tuple(map(len, recovered)), slack=len(remaining))
    return tuple(recovered)


def restrict(rows, q, groups):
    """Take all row combinations constant up to the proposed group signs."""
    basis = list(rows)
    for group in groups:
        ref = group[0][0]
        for name, b in group[1:]:
            vals = [(r.get((name,), 0)-(2*b-1)*r.get((ref,), 0)) % q for r in basis]
            i = next((i for i, v in enumerate(vals) if v), None)
            if i is None:
                continue
            scale = pow(vals[i], -1, q)
            for j, a in enumerate(vals):
                if j != i and a:
                    row = dict(basis[j])
                    for term, value in basis[i].items():
                        row[term] = (row.get(term, 0)-a*scale*value) % q
                    basis[j] = row
            basis.pop(i)
    return basis


def count(fields, ids, groups):
    from centered_integer_from_arbitrary_projected_charge_rows import acquire
    restricted = {q: restrict(rows, q, groups) for q, rows in fields.items()}
    # The extra size-120 pass in acquire can overconstrain a class on
    # heterogeneous sizes. On this family remaining ordinary groups
    # have size at least 120 and each is constant in both fields.
    result = acquire(restricted, ids, full=False)
    if result is None:
        return None
    weights, rhs = result
    return result if certify(fields, ids, weights) == rhs else None


def trial(tables, length, log):
    if tables is None:
        return False
    try:
        field = {q: moments(tables, q) for q in (3, 5)}
        for ids in chain(untyped(tables), progressions(length)):
            def maximum(w):
                return max(raw_values(tables, length, ids, w), default=0)
            groups = probe_groups(ids, maximum, log)
            fields = {q: space.on(ids) for q, space in field.items()}
            result = count(fields, ids, groups)
            if result is not None and not screen(tables, length, ids, result):
                log['tuple'] = ids
                return False
    except EmptyTable:
        return False
    return True


def read(m, s, p, t, stats):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, marker) in layouts(m, s, p, t):
        two = stats[layout] = {0: {}, 1: {}}
        l = max(max(k) for k in tensor)+1
        live = [b for b in range(2)
                if trial(pin_tests(tensor, marker, b), l, two[b])]
        if len(live) == 1:
            return live[0]
    return None
