"""Clause-free controls for the public block layout of the two amplified kernels."""

from itertools import product
from random import Random

from calibrating_independent_signs_in_two_ordered_demand_quotients import (
    Layer, basis, recover, scale, units)
from recovering_rotations_of_a_truncated_quotient_from_ordered_checks import (
    ONES, PAD, inner, lift, local, sections)


def singleton(q, seed, partial):
    B = inner(q)
    a = ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1))
    unrotated = local(B)+list(sections(q, B[1:3], ONES, 2))
    W = unrotated+list(sections(q, B[3:], a, 3))[:4+partial]
    H = basis(q, W+[PAD], 25)
    rng = Random(seed)
    signs = tuple(rng.choice((1, -1)) for _ in PAD)
    signed = [scale(q, signs, h) for h in H]
    for rows, size in ((local(B), 6), (unrotated, 2)):
        null = basis(q, (scale(q, r, h) for r in rows for h in signed), 25)
        assert len(null) == size
    # E_11 equals the local row minus the old row, modulo the prime.
    assert all(r[11] == 0 for r in H)
    rival = tuple(-b if i == 11 else b for i, b in enumerate(signs))
    assert signed == [scale(q, rival, h) for h in H]
    same_input = scale(q, PAD, signs)
    assert scale(q, same_input, rival) == lift(q, [PAD, unrotated[2]], (3, -2))
    assert len(basis(q, W, 25)) == len(H)+1
    # Old coefficient 1 becomes 3, which is zero in the ternary arm.
    assert 1 != 3 % q


def system(q, d, hidden):
    B = inner(q)
    if not hidden:
        return B[:1], B[1:3], B[3:]
    # A private repeated pair, wholly invisible to the lower evaluation,
    # plus an individual free unit. Coordinate 5 contributes to the upper.
    base = (B[0]+(0,)*3, (0,)*5+(1, 1, 0), units(8)[7])
    lower = tuple(row+(0,)*3 for row in B[1:3])
    upper = tuple(row+(0,)*3 for row in B[3:])+(units(8)[5],)
    return base, lower, upper


def check(q, seed, d, partial, hidden):
    base, lower, upper = system(q, d, hidden)
    m = len(base[0])
    n = m*d
    s = len(upper)
    count = 3*s+partial
    lo = Layer(q, d, lower, 6)
    hi = Layer(q, d, upper, (count+s-1)//s)
    if d == 9:
        old = [(0,)*(d-2)+(1, 1)]
        off = range(d-2)
    else:
        old = [(0,)*(d-3)+(1, 0, -1), (0,)*(d-3)+(0, 1, -1)]
        off = range(d-3)
    rep = [tuple(x for x in row for _ in range(m)) for row in old]
    local_rows = [(0,)*(i*m)+row+(0,)*((d-1-i)*m) for i in range(d) for row in base]
    known = local_rows+lo.generate([lo.vector(1)]*d)
    random = Random(100*q+seed)
    a = tuple(hi.vector(random.randrange(1, q**s)) for _ in range(d))
    W = known+hi.generate(a)[:count]
    H = basis(q, W+rep, n)
    assert len(H) == n-len(W)-len(rep)
    # Two independent sign patterns, each shared by both prime arms.
    coins = Random(seed)
    signs = tuple(coins.choice((1, -1)) for _ in range(n))
    signed = [scale(q, signs, h) for h in H]
    signed = [tuple((x+2*y) % q for x, y in zip(signed[i], signed[i-1]))
              for i in range(1, len(H))]+[signed[0], signed[-1]]
    random.shuffle(signed)
    got = recover(q, signed, base, lower, upper, d, 6, off, 1)
    assert got.upper_rows == count
    assert got.map_dimension == (1 if partial else s)
    assert got.local_units == (tuple(range(7, n, m)) if hidden else ())
    assert all(got.orientation[j]*signs[1] == signs[j] for j in range(n)
               if j not in got.local_units)
    # A lower-only decoder has independent unresolved whole-pair signs.
    null = basis(q, (scale(q, row, h) for row in known for h in signed), n)
    assert len(null) == (1+2*d if hidden else 1)
    if hidden:
        assert all(h[7] == 0 for h in signed)
    covered = 0
    for word in W+rep:
        x = got.separate(scale(q, signs, word))
        expect = word[::m] if word in rep else (0,)*d
        assert x == tuple(z*signs[1] % q for z in expect)
        covered += 1
    for c in product(range(q), repeat=len(old)):
        y = lift(q, W+rep, [random.randrange(q) for _ in W]+list(c))
        assert got.separate(scale(q, y, signs)) == tuple(
            signs[1]*z % q for z in lift(q, old, c))
        covered += 1
    return len(null), got.map_dimension, covered


if __name__ == "__main__":
    for args in product((3, 5), (583, 144), range(2)):
        singleton(*args)
    print("eight singleton tests, one invisible flip changes old coefficient 1 to 3")
    total = 0
    for q, d, hidden in ((3, 9, False), (5, 9, False), (5, 12, False),
                         (3, 9, True), (5, 9, True), (5, 12, True)):
        for partial in range(2+int(hidden)):
            got = [check(q, seed, d, partial, hidden) for seed in (583, 144)]
            assert got[0] == got[1]
            print("prime,blocks,private,tail", q, d, hidden, partial,
                  "lower nullity,map dimension,words per seed", got[0])
            total += sum(row[2] for row in got)
    print("total old-word comparisons", total)
