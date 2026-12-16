"""Simultaneous two-input affine updates of signed Boolean targets.

The caller supplies rows, history and eligibility, without a construction
map. Find a translation of the residual scopes. If a total leaf changes by
more than a constant, pay for its derivative by a single old position.
"""

from functools import lru_cache
from itertools import combinations

from choosing_a_pair_without_finding_a_propagation_witness import (
    affine_rows,
    pivots,
    reduce_bit,
)
from choosing_a_satisfiable_pattern_to_forbid_by_signed_leaf_permutations import (
    equations,
    kernel,
    leaf_groups,
    shifted,
)


@lru_cache(maxsize=256)
def derivatives(f):
    """An affine truth table is determined by zero and the unit vectors."""
    out = []
    for d in range(8):
        t = f ^ shifted(f, d)
        c = t & 1
        r = sum(1 << i for i in range(3) if ((t >> (1 << i)) & 1) ^ c)
        if t != sum((c ^ ((r & a).bit_count() & 1)) << a for a in range(8)):
            out.append(None)
        else:
            out.append((c, r))
    return tuple(out)


def identities(rest, I):
    """Compress the labels before binary elimination. A constant
    correction to a column equality is included in its representation.
    """
    J = sorted(I)
    idx = {j: i + 1 for i, j in enumerate(J)}
    B = pivots(
        affine_rows(tuple(idx[abs(x)] if x > 0 else -idx[-x] for x in r) for r in rest)
    )
    if 0 in B:
        return
    forms = {i: reduce_bit(B, 1 << idx[i]) for i in J}
    inverse = {0: (0, ())}
    for j in J:
        x = forms[j]
        inverse.setdefault(x >> 1, (x & 1, (j,)))
    return forms, inverse


def costed(group, tables):
    forms, inverse = tables
    vals = [forms[i] for i in group]
    ways = [None] * 8
    for m in range(8):
        y = 0
        for i in range(3):
            if m >> i & 1:
                y ^= vals[i]
        if y >> 1 in inverse:
            b, p = inverse[y >> 1]
            ways[m] = (b ^ (y & 1), p)
    return ways


def one_shift(C, ways):
    """If some derivative lacks a one-position representative, only
    try common complementation (when available) or leave the inputs fixed.
    """
    agree = False
    for f in C.values():
        for d, v in enumerate(derivatives(f)):
            if v is None or ways[v[1]] is None:
                if d == 7:
                    return 0
                agree = True
    return 1 if agree else 2


def change(P, w):
    return w | {i: c ^ (sum(w[t] for t in sites) & 1) for i, (c, sites) in P.items()}


def rule(rows, history, eligible):
    F = [tuple(sorted(set(r))) for r in rows if not any(-x in r for x in r)]
    if any(len(r) > 3 for r in F):
        return
    held = {abs(x) for r in history for x in r}
    groups = {g: T for g, T in leaf_groups(F).items() if held.isdisjoint(T)}
    leaves = {i for T in groups.values() for i in T}
    rest = [r for r in F if all(abs(x) not in leaves for x in r)]
    I, R = equations(rest, {})
    for g in groups:
        I.update(g)
    tables = identities(rest, I)
    if tables is None:
        return

    def require():
        yield from R
        for i in I & held:
            yield {i}
        for g, T in groups.items():
            typ = one_shift(T, costed(g, tables))
            if typ == 1:
                yield from map(set, combinations(g, 2))
            elif typ == 0:
                for t in g:
                    yield {t}

    if callable(eligible):
        partner = eligible
    else:
        D = {}
        for a, b in eligible:
            D[a] = b
            D[b] = a
        partner = D.get
    for S in kernel(I, require()):
        key = next(((i, j) for i in sorted(S) if (j := partner(i)) is not None), None)
        if not key:
            continue
        P = {i: (1, (i,)) for i in S}
        for g, T in groups.items():
            d = sum(1 << i for i, j in enumerate(g) if j in S)
            if not d:
                continue
            ways = costed(g, tables)
            for leaf, f in T.items():
                t, m = derivatives(f)[d]
                b, A = ways[m]
                if A or t != b:
                    P[leaf] = (t ^ b, (leaf, *A))
        return (*sorted(key), 0, 0), P


def as_given(D, Z, J, table, eligible, tuples, earlier):
    from choosing_a_pair_without_finding_a_propagation_witness import forbidden
    from keeping_one_unseen_release_in_the_ternary_strip import identify
    from recovering_the_clause_matrix_of_a_single_ternary_strip import recover

    R = recover(D)
    if not R or not (data := identify(R.program)):
        return
    back = {key: p for p, key in table.items()}
    A = [forbidden(i + 1, j + 1, u, v) for i, j, u, v in map(back.get, J)]
    answer = rule(data[0].M.rows, A, ((i + 1, j + 1) for i, j in eligible))
    if answer:
        (i, j, a, b), _ = answer
        return i - 1, j - 1, a, b
