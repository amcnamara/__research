"""Check a joint clique test on actual SAT inputs and density conditioning.

The nonlinear condition depends on an entry of the first correction set.
No single forbidden graph survives at the second correction, even though
some joint insertions survive. This is a small control, not an application
of the asymptotic circuit bound at four vertices.
"""

from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from two_buffers_for_an_affine_condition_on_disjoint_sat_blocks import (
    block,
    complete,
    pairs,
    vertex,
    weights,
)
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions
from two_independent_permission_sets_for_a_shared_linear_sketch import (
    coordinates,
    mask,
    members,
    syndrome,
)


def density():
    # A block consists of two random labels among q. The event and all
    # conditional probabilities depend only on their equality. Aggregate
    # the classes with their exact multiplicities.
    n, q = 8, 11
    law = {
        bits: Fraction((q - 1) ** sum(bits), q**n) for bits in product((0, 1), repeat=n)
    }
    assert sum(law.values()) == 1

    def rejects(z):
        return not (z[0] or z[1] or all(z[2:]))

    def fibre(s):
        return [
            x for x in law if all(a < 0 or a == b for a, b in zip(s, x, strict=True))
        ]

    probs = {}
    for s in product((-1, 0, 1), repeat=n):
        L = fibre(s)
        probs[s] = sum((law[x] for x in L if rejects(x)), Fraction(0)) / sum(
            law[x] for x in L
        )

    def score(s):
        return probs[s] / (4 ** (n - s.count(-1)))

    top = max(probs, key=score)
    assert top == (0, 0) + (-1,) * 6
    base = probs[(-1,) * n]
    assert base > Fraction(1, 4**5)
    assert all(
        probs[x] <= probs[top] * 4 ** (6 - x.count(-1))
        for x in probs
        if x.count(-1) <= 6
    )
    print(
        "cylinders, initial and restored rejection, fixed",
        len(probs),
        base,
        probs[top],
        top,
    )


B = 11
V = 12 * B


def index(*c):
    j = permission_index(V, c)
    assert tuple(sorted(c, key=abs)) == decode_corner(V, j)
    return j


def program():
    base = {
        index(*(vertex(b, i, a) for a in range(3))) for b in range(B) for i in range(4)
    }
    groups = []
    for b in range(B):
        for i, j in pairs:
            L = [
                index(-vertex(b, i, a), -vertex(b, j, a), s * vertex(b, i, (a + 1) % 3))
                for a, s in product(range(3), (-1, 1))
            ]
            groups.append(L)
    assert len(base.union(*groups)) == len(base) + 6 * B * len(pairs)
    return base, groups


def solve(C, present):
    # A linear right inverse, not independently chosen representatives.
    basis = []
    for j in members(present):
        if coordinates([C[k] for k in basis + [j]])[0] is None:
            basis.append(j)
    if len(basis) < 3:
        return None
    f = coordinates([C[k] for k in basis])[1]
    lift = [mask(basis[k] for k in members(f(i))) for i in range(8)]
    assert all(lift[i ^ j] == lift[i] ^ lift[j] for i, j in product(range(8), repeat=2))
    assert all(syndrome(C, r) == i and not r & ~present for i, r in enumerate(lift))
    return lift


def specimen():
    rng = Random(20261216)
    for trial in range(100):
        C = [rng.randrange(1, 8) for _ in range(B * 6)]
        E = [rng.choice(sorted(weights)) << (6 * i) for i in range(B)]
        left, right = solve(C, E[0]), solve(C, E[1])
        if left is None or right is None:
            continue
        b = syndrome(C, sum(E))

        def first(z, C=C, left=left, b=b, E=E):
            return z ^ E[0] ^ left[b ^ syndrome(C, z ^ E[0])]

        mark = E[0] & first(E[2]) & ~first(0)
        if mark:
            return trial, C, E, b, first, right, next(members(mark))
    raise AssertionError("no mixed control")


def large():
    trial, C, E, b, first, right, j = specimen()
    base, groups = program()
    P = Permissions(V)

    def positions(z):
        return base.union(*(groups[i] for i in members(z)))

    def guard(g):
        chosen = sum(block(g, i) == complete for i in range(3, B))
        return bool((g >> j) & 1) and chosen % 2 == 0

    def physical(S):
        g = mask(i for i, L in enumerate(groups) if L[0] in S)
        assert S == positions(g)
        assert syndrome(C, g) == b
        return guard(g)

    assert physical(positions(sum(E)))
    P.check(positions(sum(E)), True)
    kept = 0
    for mask0 in range(1 << (B - 1)):
        tail = sum(E[i + 1] for i in members(mask0))
        g = first(tail)
        assert not g & ~sum(E) and syndrome(C, g) == b
        kept += physical(positions(g))
    assert kept == 1 << (B - 2)
    x = first(E[2])
    assert physical(positions(x)) and not guard(first(0))
    P.check(positions(x), True)
    passed = failed = 0
    for mask1 in range(1 << (B - 3)):
        K = sum(complete << ((i + 3) * 6) for i in members(mask1))
        y = x | K | right[syndrome(C, K)]
        assert x & ~y == 0 and not y & ~(K | sum(E[:3]))
        S = positions(y)
        assert physical(S) == (mask1.bit_count() % 2 == 0)
        if mask1:
            P.check(S, False)
            if guard(y):
                passed += 1
            else:
                failed += 1
        if mask1.bit_count() == 1:
            assert not guard(y)
        elif mask1.bit_count() == 2:
            assert guard(y)
    print("permissions, trial, syndrome, mark", 8 * comb(V, 3), trial, b, j)
    print("retained good, good nonempty, missed nonempty", kept, passed, failed)
    print("sample and anchor required", len(positions(sum(E))), len(positions(x)))


if __name__ == "__main__":
    density()
    large()
