"""Use separate counts when a common signed direction is hard to find.

All grouping uses the same ordered coordinates and a common sign at
every prime. A large product is a reason to leave the trial alive.
"""
from itertools import chain, product

from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, gram_screen, moments, pin_tests, progressions,
)
from signed_directions_in_several_numbered_field_rows import untyped


def blocks(projected, ids):
    """Group simultaneous columns over all fields up to *one* reversal."""
    classes = {}
    for i in ids:
        c = tuple(r.get((i,), 0) % q for q, rows in projected.items() for r in rows)
        d = tuple(-r.get((i,), 0) % q for q, rows in projected.items() for r in rows)
        flip = d in classes and d != c
        classes.setdefault(d if flip else c, []).append((i, int(not flip)))
    return tuple(tuple(s) for s in classes.values())


def aggregate(projected, groups):
    """Rewrite as constants plus an integer coefficient per block."""
    for q, rows in projected.items():
        for r in rows:
            c = r.get((), 0)
            coef = []
            for group in groups:
                val = r.get((group[0][0],), 0)
                assert all((val*(2*b-1)-r.get((i,), 0)) % q == 0 for i, b in group)
                c -= val*sum(1-b for _, b in group)
                coef.append(val)
            yield q, c, coef


def combine(projected, ids, bounds, stats):
    """bounds(group) must include every real count of a genuine short word.

    The public implementation below uses the global Gram test. Tests
    on large generated files use verified consequences on private banks.
    """
    groups = blocks(projected, ids)
    choices = []
    size = 1
    for group in groups:
        allowed = tuple(bounds(group))
        if not allowed:
            stats['empty block'] = True
            return False
        choices.append(allowed)
        size *= len(allowed)
    stats.update(sizes=list(map(len, groups)), cost=size)
    if size > len(ids)+1:
        stats['over cap'] = True
        return True
    eq = list(aggregate(projected, groups))
    for v in product(*choices):
        if all((c+sum(a*b for a, b in zip(coef, v, strict=True))) % q == 0
               for q, c, coef in eq):
            stats['survivor'] = v
            return True
    return False


def trial(tables, length, stats):
    if tables is None:
        return False

    def options(group):
        return (w for w in range(len(group)+1)
                if gram_screen(tables, length+1, {}, total=(group, w)))

    try:
        fields = {q: moments(tables, q) for q in (3, 5)}
        for ids in chain(untyped(tables), progressions(length)):
            projected = {q: p.on(ids) for q, p in fields.items()}
            log = {}
            if not combine(projected, ids, options, log):
                stats.update(log)
                stats['tuple'] = ids
                return False
    except EmptyTable:
        return False
    return True


def read(m, s, p, t, stats):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, marker) in layouts(m, s, p, t):
        details = stats[layout] = {0: {}, 1: {}}
        n = max(max(k) for k in tensor)+1
        alive = [b for b in (0, 1)
                 if trial(pin_tests(tensor, marker, b), n, details[b])]
        if len(alive) == 1:
            return alive[0]
    return None
