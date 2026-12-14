"""Recognize the exact one-extra-quadratic row-space promise.

Input rows are sets of squarefree monomial masks, including zero for
the constant one. A certificate contains a suffix-first ordered list of
products and directions, in the original coordinates.
"""
from choosing_two_affine_factors_by_their_common_difference import (
    add, cut, differ, facets, first, insert, kernel, thin, trials)
from selecting_an_affine_product_with_cubic_coefficient_equations import (
    ProductSections, factors)


def verified_products(n, F):
    """Independent actual products. Complete on deficiency at most one."""
    if all(factors(f) is not None for f in F):
        return F
    oracle = ProductSections(n, F)
    found = []
    for _ in F:
        for test in kernel(len(F), found):
            r = oracle.find([(test, 1)])
            if r is not None:
                found.append(r[0])
                break
        else:
            break
    return [add(F, z) for z in found]


def peel(n, F):
    """Keep every variable. Replace moving rows by pairwise sums."""
    heads = []
    while F:
        v = first(n, F)
        if not v:
            break
        p = next(f for f in F if differ(f, v))
        heads.append((p, v))
        F = [f if not differ(f, v) else f ^ p for f in F if f != p]
    return F, heads[::-1]


def ordered(n, F):
    G = verified_products(n, F)
    if len(G) == len(F):
        tail, word = peel(n, G)
        if not tail:
            return word


def certificate(n, F):
    """Return an ordered subspace of codimension zero or one, or None."""
    G = verified_products(n, F)
    if len(G) < len(F):
        if len(G)+1 == len(F):
            return ordered(n, G)
        return None
    U, suffix = peel(n, G)
    if len(U) <= 1:
        return suffix
    for v, _, _, _ in trials(n, U):
        K, _, _ = cut(n, U, v)
        word = ordered(n, K)
        if word is not None:
            p = next(f for f in U if differ(f, v))
            return word+[(p, v)]+suffix


def recognize(n, rows):
    """Decide membership, even if the row system is inconsistent.

    No SAT solver, supplied order, or basis of products is needed.
    """
    R = [set(f) for f in rows]
    if n < 0 or any(t < 0 or t >> n or t.bit_count() > 2 for f in R for t in f):
        raise ValueError("not a quadratic row system")
    F = thin(n, R)
    if len(F) > n+1:
        return None
    out = certificate(n, F)
    if out is not None:
        seen = []
        for f, v in out:
            assert factors(f) is not None and differ(f, v)
            assert not any(differ(g, v) for g in seen)
            seen.append(f)
        assert len(thin(n, F+seen)) == len(F)
        assert len(F)-1 <= len(seen) == len(thin(n, seen)) <= len(F)
    return out


def chart(n, word):
    """Turn a certificate into an ordered list of (flag, activation).

    Both entries use the original affine coordinates. An empty activation
    is a free slot. The linear part of every activation lies in the span
    of the subsequent flags.
    """
    slots = []
    piv = {}

    def fresh(g):
        return insert(piv, sum(set(g)-{0})) is not None
    for f, v in word:
        a = differ(f, v)
        g = next(h for h in facets(n, f) if differ(h, v))
        if fresh(a):
            slots.append((a, set()))
        if not fresh(g):
            raise ValueError("not a fresh transverse flag")
        slots.append((g, a))
    for i in range(n):
        h = {1 << i}
        if fresh(h):
            slots.append((h, set()))
    assert len(slots) == n
    return slots[::-1]
