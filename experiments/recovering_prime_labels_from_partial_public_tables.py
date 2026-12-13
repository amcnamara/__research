"""A public SAT proposal from signed, incomplete addition tables.

Only the literal input and the public sign enter proposal(). Failure to fit a
chart is inconclusive. The returned address uses the registered half split.
"""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt

from compressed_public_address_on_a_verified_sat_assignment import Selector
from local_prime_equations_for_a_first_public_prism_pair import (
    independent, pins, reduce_rows,
)


def groups(rows):
    """Require disjoint cliques on asserted literals and one common prime."""
    adj = defaultdict(set)
    for row in rows:
        if len(row) == 2:
            i, j = (-l for l in row)
            adj[i].add(j)
            adj[j].add(i)
    if not adj or len({abs(i) for i in adj}) != len(adj):
        return None
    p = 1+len(next(iter(adj.values())))
    if p < 5 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        return None
    owner = {}
    cells = []
    for a in sorted(adj):
        if abs(a) in owner:
            continue
        group = adj[a] | {a}
        if len(group) != p or any(adj[i] | {i} != group for i in group):
            return None
        for i in group:
            owner[abs(i)] = len(cells), i
        cells.append(tuple(sorted(group)))
    return p, cells, owner


def partition(rows, cells, owner):
    """Read cross exclusions and validate private completions by unit closure."""
    local = [[] for _ in cells]
    blocks = defaultdict(set)
    wires = {}
    for row in rows:
        ids = {owner[abs(l)][0] for l in row if abs(l) in owner}
        if len(ids) == 1:
            i, = ids
            for l in row:
                if abs(l) not in owner and wires.setdefault(abs(l), i) != i:
                    return None
            local[i].append(row)
        elif len(ids) == 3 and all(owner[abs(l)][1] == -l for l in row):
            order = sorted(owner[abs(l)] for l in row)
            blocks[tuple(sorted(ids))].add(tuple(x for _, x in order))
        else:
            return None
    complete = {}
    for g, rows in zip(cells, local):
        for a in (None, *g):
            view = reduce_rows(rows, {abs(x): int((x == a) == (x > 0)) for x in g})
            if a is None:
                if view is not None:
                    return None
            elif view is None or view[1]:
                return None
            else:
                complete[a] = view[0]
    return complete, blocks


def clean(p, allowed):
    """Keep genuine rows after fewer than p extra completions on a regular table.

    Remove every triple with all three counts above the baseline, including
    possible originals. The later kernel check decides whether enough remain.
    """
    d = len(allowed) // p
    freq = Counter(x for row in allowed for x in row)
    return [row for row in allowed if any(freq[x] <= d for x in row)]


def table_basis(p, allowed):
    return independent(({x: 1 for x in row} for row in allowed), p)


def digit(p, scope, allowed):
    basis = table_basis(p, allowed)
    if len(basis) != 3*p-3:
        return None
    for free in set(x for g in scope for x in g) - basis.keys():
        values = {free: 1}
        for i, row in sorted(basis.items()):
            values[i] = -sum(v*values.get(j, 0) for j, v in row.items()) % p
        f = {x: values.get(x, 0) for g in scope for x in g}
        if all(len({f[x] for x in g}) == p for g in scope):
            return f
    return None


def coordinates(clauses, *, retain=clean, normalize=None):
    """Recover the local digit tables before choosing a global solve."""
    clauses = tuple(map(tuple, clauses))
    start = pins(clauses)
    view = reduce_rows(clauses, start) if start is not None else None
    if view is None:
        return None
    word, residual = view
    public = groups(residual)
    if public is None:
        return None
    p, cells, owner = public
    access = partition(residual, cells, owner)
    if access is None:
        return None
    completions, blocks = access
    reference, equations = {}, []
    for names, excluded in blocks.items():
        scope = [cells[i] for i in names]
        allowed = [t for t in product(*scope) if t not in excluded]
        f = digit(p, scope, retain(p, allowed))
        if f is None:
            return None
        row, constant = {}, 0
        for i, g in zip(names, scope):
            ref = reference.setdefault(i, {x: f[x] for x in g})
            x, y = g[:2]
            a = (f[y]-f[x])*pow(ref[y]-ref[x], -1, p) % p
            b = (f[x]-a*ref[x]) % p
            if any((a*ref[z]+b) % p != f[z] for z in g):
                return None
            row[i+1] = a
            constant += b
        if constant % p:
            row[0] = constant % p
        if normalize is not None:
            factor = normalize(p, f, allowed)
            if not factor:
                return None
            row = {i: (v*factor) % p for i, v in row.items()}
        equations.append(row)
    return p, cells, word, completions, reference, equations


def finish(clauses, chart, equations):
    """Solve the specified affine rows in the recovered public coordinates."""
    p, cells, fixed, completions, reference, _ = chart
    word = dict(fixed)
    basis = independent(equations, p)
    if 0 in basis or len(basis) != len(cells):
        return None
    point = {0: 1}
    for i, row in sorted(basis.items()):
        point[i] = -sum(v*point.get(j, 0) for j, v in row.items()) % p
        chosen, = (x for x, v in reference[i-1].items() if v == point[i])
        word.update(completions[chosen])
    full = {abs(l): word.get(abs(l), 0) for row in clauses for l in row}
    if all(any(full[abs(l)] == int(l > 0) for l in row) for row in clauses):
        return full
    return None


def read(clauses, *, retain=clean):
    """Try one local coordinate frame and one global elimination."""
    clauses = tuple(map(tuple, clauses))
    chart = coordinates(clauses, retain=retain)
    return None if chart is None else finish(clauses, chart, chart[-1])


def proposal(clauses, sign):
    if sign not in (0, 1):
        raise ValueError("public mark")
    clauses = tuple(map(tuple, clauses))
    word = read(clauses)
    return None if word is None else Selector(word, clauses, sign)
