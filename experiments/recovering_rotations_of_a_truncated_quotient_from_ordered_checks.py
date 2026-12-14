"""Check every possible multiplier for complete and partial top coefficients.

The old component can live on the middle block only. The recognizer gets no
old word, upper multiplier, seed, truncation length or retained row list.
"""
from itertools import product
from mixing_the_lower_and_upper_checks_at_different_public_pivots import (
    E, basis, certify, check_matrix, lift, pivots, prod)


def inner(q):
    B = basis(q)
    # Scale at a public pivot so the old constant is outside B and differs
    # from our base row by one occupied upper symbol.
    first = tuple(tuple(x*(1+(i == 1)) % q for i, x in enumerate(row)) for row in B[:3])
    assert len(pivots(q, first+((1,)*5,))[0]) == 4
    return first+B[3:]


def evaluate(q, coeffs, t):
    r = (0, 0)
    for a, b in reversed(coeffs):
        x, y = prod(q, r, (t % q, t//q))
        r = ((x+a) % q, (y+b) % q)
    return r


def twist(q, a, poly):
    return tuple(prod(q, b, evaluate(q, poly, i)) for i, b in enumerate(a))


def sections(q, S, a, k):
    for j in range(k):
        for e in E:
            symbols = twist(q, a, [(0, 0)]*j+[e])
            yield sum((lift(q, S, x) for x in symbols), ())


def hits(q, H, w):
    return all(sum(x*y for x, y in zip(row, w)) % q == 0 for row in H)


def rotations(q, H, S, k):
    # Independently expand the inclusion map by applying it to each
    # individual coordinate, solve at the base prime, list the full space.
    def column(i):
        a = [(0, 0)]*5
        a[i//2] = E[i % 2]
        return [sum(x*y for x, y in zip(row, w)) % q
                for w in sections(q, S, a, k) for row in H]
    cols = list(zip(*(column(i) for i in range(10))))
    null = check_matrix(q, cols)
    assert len(null) in (0, 2, 4)
    if not null:
        return {((0, 0),)*5}
    all_words = set()
    for c in product(range(q), repeat=len(null)):
        z = lift(q, null, c)
        all_words.add(tuple(zip(z[::2], z[1::2])))
    assert len(all_words) == q**len(null)
    return all_words


PAD = (0,)*10+(1,)*5+(0,)*10
ONES = ((1, 0),)*5


def local(B):
    return [(0,)*(i*5)+B[0]+(0,)*(20-i*5) for i in range(5)]


def recover(q, H):
    B = inner(q)
    old = [PAD] if hits(q, H, PAD) else []
    upper_count = 25-len(pivots(q, H)[0])-len(old)-9
    K, r = divmod(upper_count, 2)
    assert K == 2
    alternatives = []
    for k in (1, 2, 3):
        W = rotations(q, H, B[3:], k)
        good = {a for a in W if all(any(x) for x in a)}
        cert = certify(q, H, 5, B[:1], B[1:3], B[3:], 2, k)
        assert bool(cert) == bool(good)
        if good:
            assert cert[0] == 6 and cert[2] in good
        alternatives.append((W, good))
    lower = rotations(q, H, B[1:3], 2)
    assert lower == {(s,)*5 for s in product(range(q), repeat=2)}
    exact = set()
    for a in alternatives[1][1]:
        rows = list(sections(q, B[3:], a, K+1))
        if all(hits(q, H, w) for w in rows[:upper_count]):
            exact.add(a)
    assert len(exact) == (q-1 if r else q*q-1)
    # Use a fixed public choice to reproduce every printed null equation.
    A = min(exact)
    pieces = local(B)+list(sections(q, B[1:3], ONES, 2))+list(sections(q, B[3:], A, K+1))[:upper_count]
    G = pieces+old
    assert len(G) == len(pivots(q, G)[0]) == 25-len(pivots(q,H)[0])
    assert all(hits(q, H, w) for w in G)
    return alternatives, exact, G, len(old)


def test(q, x, partial):
    B = inner(q)
    a = ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1))
    W = local(B)+list(sections(q, B[1:3], ONES, 2))+list(sections(q, B[3:], a, 3))[:4+partial]
    H = check_matrix(q, W+([PAD] if x else []))
    A, exact, G, p = recover(q, H)
    assert x == p and a in exact
    field = list(product(range(q), repeat=2))
    assert exact == {twist(q, a, [s]) for s in field if any(s) and (not partial or not s[1])}
    for i, (M, good) in enumerate(A):
        assert M == {twist(q, a, c) for c in product(field, repeat=2-i)}
        assert len(good) == ((q*q-1)*(q*q-4), q*q-1, 0)[i]
    # Every old coefficient can be obtained by a unique subtraction.
    left = G[:-1] if p else G
    _, inv = pivots(q, left)
    tests = 0
    for y in range(q if x else 1):
        for i in range(1+len(W)):
            w = lift(q, W, [int(i == j) + 1 for j in range(len(W))])
            w = tuple((z+y*t) % q for z, t in zip(w, PAD))
            assert hits(q, H, w)
            assert [u for u in range(q) if len(
                pivots(q, inv+[[(z-u*t) % q for z, t in zip(w, PAD)]])[0]) == len(inv)] == [y]
            tests += 1
    if x:
        j = next(i for i, row in enumerate(B[3:]) if row[1])
        b = list(a)
        b[2] = tuple((c+d) % q for c, d in zip(a[2], E[j]))
        rows = list(sections(q, B[3:], b, 2))
        # Monomials alone accept a spurious multiplier, their power-basis
        # multiples do not.
        assert [hits(q, H, w) for w in rows] == [True, False, True, False]
        assert tuple(b) not in A[1][0]
        print("weak", q, [hits(q, H, w) for w in rows])
    print("full", q, p, partial, len(H), [len(g) for _, g in A], len(exact), tests, flush=True)


if __name__ == "__main__":
    for args in product((3, 5), range(2), range(2)):
        test(*args)
