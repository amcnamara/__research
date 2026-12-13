"""Use forced invisible affine equations before the archived quadratic count."""

from functools import lru_cache

from acquiring_a_partial_multiplication_space_from_signed_triples import acquire
from affine_products_on_an_invisible_public_space import close
from closed_public_products_below_the_last_degree import bits, search
from quadratic_root_rank_for_closed_additions import QuadraticFiber


def packed(polys):
    coeff = {}
    for i,f in enumerate(polys):
        for t in f:
            if t.bit_count()>2:
                raise ValueError("only quadratic polynomials")
            coeff[t] = coeff.get(t,0) ^ (1<<i)

    def at(x):
        v = coeff.get(0,0)
        while x:
            a = x & -x
            x ^= a
            v ^= coeff.get(a,0)
            for b in bits(x):
                v ^= coeff.get(a|b,0)
        return v
    return at


def fiber(n, eqs, forced=()):
    linear = packed(forced)
    quadratic = packed(eqs)
    if any(t.bit_count()>1 for f in forced for t in f):
        raise ValueError("a prior row was nonlinear")

    @lru_cache(maxsize=65536)
    def residual(z):
        return linear(z),quadratic(z)
    return QuadraticFiber(n,len(eqs),residual)


def valid(rows, word):
    return all(any(word[abs(i)]==int(i>0) for i in row) for row in rows)


def recover(rows, strengthen=False):
    """Accept only a checked word. Return impossible only on a complete count."""
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,{}
    n,eqs,expand,gates,free = parsed
    before = fiber(n,eqs)
    notes = dict(inputs=n,gates=gates,free=free,rank=before.rank)
    work = close(n,2,eqs)[0] if strengthen else eqs
    candidates,report = search(n,2,work)
    notes.update(width=len(report["closed"]),leaves=report["leaves"])
    if candidates:
        for z in candidates:
            word = expand(z)
            if valid(rows,word):
                return "verified",word,notes
        return "outside",None,notes

    # The complete list contained no assignment satisfying work. Thus
    # every true evaluation vanishes on each member of the closed space.
    after = fiber(n,eqs,report["closed"])
    notes.update(reduced=after.rank)
    if after.rank > len(rows).bit_length():
        return "outside",None,notes
    total = after.count()
    notes.update(count=total << free)
    if not total:
        return "impossible",None,notes
    word = expand(after.unrank_bits(0))
    if valid(rows,word):
        return "verified",word,notes
    return "outside",None,notes
