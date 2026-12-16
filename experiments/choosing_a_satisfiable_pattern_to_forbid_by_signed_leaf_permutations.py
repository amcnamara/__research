"""A public, checked move at the safe-prohibition interface.

Collect total three-input leaf functions modulo complement, then compute
the allowed simultaneous input flips by small stabilizers. The resulting
permutation must pass a whole-clause check, even on unrelated inputs.
Failure of the test is inconclusive. CNF literals are one-based.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import chain, islice

from choosing_a_pair_without_finding_a_propagation_witness import pivots, reduce_bit


def position(tup, row):
    return sum(1 << j for j, x in enumerate(tup) if -x in row)


def table(args, i, rows):
    """The truth mask of the leaf in ordinary signed coordinates."""
    seen = 0
    positive = 0
    for a in range(8):
        bad = 0
        for r in rows:
            if not any(
                (x > 0) == (a >> j & 1)
                for j, p in enumerate(args)
                for x in r
                if abs(x) == p
            ):
                # This row has to be satisfied by i alone.
                bad |= 1 if i in r else 2
        if bad not in (1, 2):
            return None
        seen += 1
        if bad == 1:
            positive |= 1 << a
    assert seen == 8
    return positive


def leaf_groups(F):
    counts = defaultdict(int)
    for r in F:
        for x in r:
            counts[abs(x)] += 1
    rows = {i: [] for i, k in counts.items() if k == 6}
    for r in F:
        for x in r:
            if abs(x) in rows:
                rows[abs(x)].append(r)
    groups = defaultdict(dict)
    for i, X in rows.items():
        args = tuple(sorted({abs(x) for r in X for x in r} - {i}))
        if (
            len(args) != 3
            or any(j in rows for j in args)
            or any(len(r) != 3 for r in X)
        ):
            continue
        f = table(args, i, X)
        if f is not None:
            groups[args][i] = f
    return {
        args: T
        for args, T in groups.items()
        if len({min(x, x ^ 255) for x in T.values()}) == len(T)
    }


@lru_cache(maxsize=2048)
def shifted(f, d):
    return sum(1 << a for a in range(8) if f >> (a ^ d) & 1)


def center(f):
    return min(f, 255 ^ f)


@lru_cache(maxsize=4096)
def orthogonal(n, S, leaf):
    """Tiny local stabilizer. S is a set of truth masks, or of forbidden tuples."""
    if leaf:
        ok = [d for d in range(8) if all(center(shifted(t, d)) in S for t in S)]
    else:
        ok = [d for d in range(1 << n) if all((t ^ d) in S for t in S)]
    basis = []
    span = {0}
    for i in range(1, 1 << n):
        if i not in span and all((i & d).bit_count() % 2 == 0 for d in ok):
            basis.append(tuple(j for j in range(n) if i >> j & 1))
            span.update([p ^ i for p in span])
    assert len(ok) * len(span) == 1 << n
    return basis


def equations(F, groups):
    active = {i for T in groups.values() for i in T}
    I = set()
    scopes = {}
    for r in F:
        key = tuple(sorted(abs(x) for x in r))
        if any(x in active for x in key):
            continue
        I.update(key)
        # Up to eight forbidden tuples per residual scope.
        scopes[key] = scopes.get(key, 0) | 1 << position(key, r)

    def emit():
        for key, B in scopes.items():
            S = frozenset(i for i in range(1 << len(key)) if B >> i & 1)
            for row in orthogonal(len(key), S, False):
                yield {key[j] for j in row}
        for key, T in groups.items():
            S = frozenset(map(center, T.values()))
            for row in orthogonal(3, S, True):
                yield {key[j] for j in row}

    for key in groups:
        I.update(key)
    return I, emit()


def kernel(I, rows):
    """Sparse binary elimination. One nonzero vector per free column."""
    D = {}
    for r in rows:
        while r:
            i = max(r)
            if i not in D:
                D[i] = r
                break
            r.symmetric_difference_update(D[i])
    K = sorted(D)
    for first in sorted(I - D.keys()):
        S = {first}
        for i in K:
            if len(S & D[i]) & 1:
                S.add(i)
        yield S


def permutation(I, S, groups):
    P = {i: -i if i in S else i for i in I}
    for args, T in groups.items():
        d = sum(1 << j for j, x in enumerate(args) if x in S)
        where = {center(f): i for i, f in T.items()}
        for i, f in T.items():
            g = shifted(f, d)
            k = where[center(g)]
            P[i] = k if T[k] == g else -k
    return P


def single_swap_class(I, E, groups):
    """Try a shift changing only one class of two-output groups.

    A two-element permutation has an additive swap bit. Group equal
    linear functionals first. The final clause check is still required.
    """
    shifts = kernel(I, E)
    prefix = list(islice(shifts, 4 * len(I).bit_length() + 1))
    if len(prefix) <= 4 * len(I).bit_length():
        signatures = defaultdict(int)
        for args, T in groups.items():
            if len(T) != 2:
                continue
            f = next(iter(T.values()))
            row = 0
            for j, S in enumerate(prefix, 1):
                d = sum(1 << k for k, x in enumerate(args) if x in S)
                if center(shifted(f, d)) != center(f):
                    row |= 1 << j
            if row:
                signatures[row] += 1
        if signatures:
            best = min(signatures, key=lambda r: (signatures[r], r))
            B = pivots(r | (r == best) for r in signatures)
            if 0 not in B:
                flip = set()
                for j, S in enumerate(prefix, 1):
                    if reduce_bit(B, 1 << j) & 1:
                        flip.symmetric_difference_update(S)
                if flip:
                    yield flip
    yield from prefix
    yield from shifts


def transform(P, x):
    return P[x] if x > 0 else -P[-x]


def act(P, w):
    return {i: w[abs(v)] ^ (v < 0) for i, v in P.items()}


def check(F, P, move):
    """Independent check of the signed map. Either selected position flips."""
    i, j, a, b = move
    if i >= j or a not in (0, 1) or b not in (0, 1):
        return False
    U = {tuple(sorted(r)) for r in F}
    if {abs(x) for r in U for x in r} != set(P):
        return False
    if set(map(abs, P.values())) != set(P):
        return False
    if not (P.get(i) == -i or P.get(j) == -j):
        return False
    return all(tuple(sorted(transform(P, x) for x in r)) in U for r in U)


def rule(rows, history, eligible):
    """Input list or public partner lookup. The latter returns a neighbour or None."""
    F = [tuple(set(r)) for r in chain(rows, history) if not any(-x in r for x in r)]
    if any(len(r) > 3 for r in F):
        return
    if callable(eligible):
        neighbour = eligible
    else:
        N = {}
        for i, j in eligible:
            N[i] = j
            N[j] = i
        neighbour = N.get
    groups = leaf_groups(F)
    I, E = equations(F, groups)
    for S in single_swap_class(I, E, groups):
        for i in sorted(S):
            j = neighbour(i)
            if j is None or i == j:
                continue
            P = permutation(I, S, groups)
            move = (*sorted((i, j)), 0, 0)
            if check(F, P, move):
                return move, P
            return None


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
