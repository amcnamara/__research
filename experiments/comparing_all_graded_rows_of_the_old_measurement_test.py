"""Test whether *all* leading spaces of the binary consistency test change.

This uses the reduced old coordinates after eliminating affine gate definitions.
The support condition concerns the filler columns of the old blocks.
"""

from itertools import combinations
from math import comb
from random import Random

from checking_the_old_clauses_under_every_proposed_power_address import combine
from prolonging_quadratic_tests_on_the_public_address import ones
from testing_unequal_private_dimensions_on_two_signed_words import CORE


class Cube:
    def __init__(self, n, d):
        self.n = n
        self.d = d
        self.start = [sum(comb(n, k) for k in range(j)) for j in range(d + 2)]
        self.mons = [
            sum(1 << i for i in S)
            for k in range(d + 1)
            for S in combinations(range(n), k)
        ]
        self.index = {v: i for i, v in enumerate(self.mons)}
        self.times = [
            [1 << self.index[v | (1 << i)] for v in self.mons[: self.start[d]]]
            for i in range(n)
        ]

    def clause(self, C):
        v = 1
        for t in C:
            p = self.mul(v, abs(t) - 1)
            v = p if t < 0 else v ^ p
        return v

    def linear(self, mask, offset=0):
        return (mask << 1) | offset

    def mul(self, v, i):
        t = self.times[i]
        x = 0
        for j in ones(v):
            x ^= t[j]
        return x

    def close(self, initial):
        # Highest-degree pivots. At closure every row with room to multiply
        # lies in the span of exactly the pivots which have been multiplied.
        stack = list(initial)
        rows = {}
        while stack:
            v = stack.pop()
            while v:
                p = v.bit_length() - 1
                if p in rows:
                    v ^= rows[p]
                else:
                    rows[p] = v
                    if p < self.start[self.d]:
                        support = list(ones(v))
                        for tab in self.times:
                            x = 0
                            for k in support:
                                x ^= tab[k]
                            stack.append(x)
                    break
        return rows

    def profile(self, rows):
        return [
            sum(i not in rows for i in range(a, b))
            for a, b in zip(self.start, self.start[1:])
        ]

    def leading(self, rows):
        return {
            i: v >> (j := self.start[self.mons[i].bit_count()]) << j
            for i, v in rows.items()
        }


def inside(v, rows):
    while v:
        i = v.bit_length() - 1
        if i not in rows:
            return False
        v ^= rows[i]
    return True


def equal(a, b):
    return a.keys() == b.keys() and all(inside(v, b) for v in a.values())


def local(start=0, f=0):
    # One extra gate h is (not a) AND (not x2). The assignment 100000
    # to the old core violates only (2,3,5) and is forced at a=1.
    a, h = 7, 8
    C = [c for c in CORE if c != (2, 3, 5)]
    C.extend([(-h, -a), (-h, -2), (h, a, 2), (-h, 3, 5)])
    C.extend([(-a, 1), *((-a, -i) for i in (2, 3, 4, 5, 6, h))])
    C.extend((-a, -j) for j in range(9, 9 + f))
    return [tuple(x + start if x > 0 else x - start for x in c) for c in C]


def times(a, b, d):
    return [
        sum(x * b[k - i] for i, x in enumerate(a) if i <= k and k - i < len(b))
        for k in range(d + 1)
    ]


def predicted(local_profile, payload, b, q, p, tail, d=3):
    inactive = local_profile[:]
    inactive[1] -= 1
    out = [0] * (d + 1)
    for j in range(min(d + 1, b)):
        v = payload[:]
        for _ in range(b - j):
            v = times(v, inactive, d)
        for _ in range(max(0, p * (b - j) - q)):
            v = times(v, [1, 1], d)
        for i, x in enumerate(v[: d + 1 - j]):
            out[i + j] += comb(b, j) * x
    for i, x in enumerate(tail):
        out[b + i] += x
    return out


def static(v, base, rhs):
    """Images of ordinary equation multiples on top of the closed old rows,
    recorded separately through each degree, with no extra multiplications
    of their cancellations."""
    rows = {}
    yield 0, {i: x for i, x in base.items() if i == 0}
    for k in range(1, v.d + 1):
        terms = [x for j, x in base.items() if j < v.start[k + 1]]
        for f in rhs:
            for j in range(v.start[k - 1], v.start[k]):
                y = f
                for i in ones(v.mons[j]):
                    y = v.mul(y, i)
                terms.append(y)
        for t in terms:
            while t:
                idx = t.bit_length() - 1
                if idx not in rows:
                    rows[idx] = t
                    break
                t ^= rows[idx]
        yield k, rows


def panel(b, q, p, seed, payload=False, targets=None, aligned=False, d=3):
    rng = Random(seed)
    h = Cube(8, d)
    local_lines = h.close(map(h.clause, local()))
    prof = h.profile(local_lines)
    assert prof == [1, 7, 15, 0]  # the clamped gate is redundant in the binary quotient
    active = 1 << 6
    assert not any(inside(h.linear(active, x), local_lines) for x in range(2))
    coeff = []
    for i in range(b):
        while True:
            cols = [rng.getrandbits(q) for _ in range(8 + p)]
            if targets is not None:
                assert p == 1
                cols[-1] = targets[i]
                if aligned:
                    cols[:-1] = [targets[i] * rng.randrange(2) for _ in range(8)]
            if targets is not None or combine(cols[8:])[1] == q:
                coeff.extend(cols)
                break
    ct = 0
    for i in range(b):
        ct ^= coeff[i * (8 + p)] ^ coeff[i * (8 + p) + 6]
    if payload:
        coeff.extend(rng.getrandbits(q) for _ in range(8))
    target = ct ^ (coeff[-2] ^ coeff[-8] if payload else 0)

    def support(u):
        return sum(
            any(
                (x & u).bit_count() % 2
                for x in coeff[(8 + p) * i + 8 : (8 + p) * (i + 1)]
            )
            for i in range(b)
        )

    distance = min(support(u) for u in range(1, 1 << q))
    v = Cube(len(coeff), d)
    C = [v.clause(row) for i in range(b) for row in local(i * (8 + p), p)]
    if payload:
        C.extend(v.clause(row) for row in local(b * (8 + p)))
    base = v.close(C)
    forms = [sum(((a >> k) & 1) << j for j, a in enumerate(coeff)) for k in range(q)]
    profiles = []
    lead0 = first = None
    flags = []
    for z in range(1 << q):
        rhs = [v.linear(x, (z >> k) & 1) for k, x in enumerate(forms)]
        lines = v.close(C + rhs)
        lead = v.leading(lines)
        if lead0 is None:
            first = lines
            lead0 = lead
        assert equal(first, lines) == (z == 0)
        actual = v.profile(lines)
        strict = True
        for k, W in static(v, base, rhs):
            U = {i: x for i, x in lines.items() if i < v.start[k + 1]}
            strict &= equal(U, W)
        flags.append((equal(lead0, lead), strict))
        if distance >= d:
            assert all(flags[-1])
            expected = predicted(
                prof, prof if payload else [1], b, q, p, [1] if b == d else [], d
            )
            assert expected == actual, (b, z, expected, actual)
        if b + 1 == d and not payload and targets is None:
            expected = predicted(prof, [1], b, q, p, [int(z == ct)], d)
            assert expected == actual, (b, z, expected, actual)
        profiles.append(tuple(actual))
    report = sorted(set(profiles))
    print(
        "blocks",
        b,
        "coefficients",
        targets or p,
        "payload",
        payload,
        "distance",
        distance,
        "aligned",
        aligned,
        "target",
        target,
        "profiles",
        report,
        "same top",
        sum(t for t, _ in flags),
        "strict",
        sum(s for _, s in flags),
        flush=True,
    )
    if aligned or (targets is None and not payload and b < d):
        assert len(report) > 1


def linked():
    """Compare against the stand-alone nonlinear continuation and its whole
    projected line space. The two actual affine forms keep their input names.
    """
    b = 5
    n = 9 * b
    rng = Random(1876)
    coeff = []
    for col in [1, 2, 3, 1, 2]:
        coeff.extend(rng.randrange(4) for _ in range(8))
        coeff.append(col)
    forms = [
        sum(((a >> k) & 1) << j for j, a in enumerate(coeff)) ^ (1 << (n + k))
        for k in range(2)
    ]
    assert (
        min(
            sum(((x >> (9 * j + 8)) & 1) for j in range(b))
            for x in [*forms, forms[0] ^ forms[1]]
        )
        == 3
    )
    v = Cube(n + 6, 3)
    u = Cube(6, 3)
    old = [v.clause(row) for j in range(b) for row in local(9 * j, 1)]
    old.extend(v.linear(x) for x in forms)
    p = predicted([1, 7, 15, 0], [1], 5, 2, 1, [], 3)

    def embed(t):
        return sum(1 << v.index[u.mons[i] << n] for i in ones(t))

    # Test both partial and complete sets of forbidden triples, and a pin.
    gates = [
        (-3, 1),
        (-3, 2),
        (3, -1, -2),
        (3, 4, -5),
        (-3, 4, 5),
        (3, -4, 5),
        (-3, -4, -5),
        (-5, 6),
        (-6, 5),
    ]
    cases = [
        ("and-xor", gates),
        ("clamped", gates + [(6,)]),
        ("complement", gates + [(-6,)]),
        ("missing", CORE[1:]),
        ("core", CORE),
        ("false", CORE + [(1,)]),
    ]
    for label, cnf in cases:
        new = [u.clause(c) for c in cnf]
        separate = u.close(new)
        whole = v.close(old + [embed(x) for x in new])
        profile = u.profile(separate)
        assert times(p, profile, 3) == v.profile(whole)
        # Degree pivots alone do not give an intersection. Reduce the 42
        # squarefree monomials in the six observed bits through degree three.
        residual = {}
        for j in range(len(u.mons)):
            reduced = 1 << v.index[u.mons[j] << n]
            while reduced:
                k = reduced.bit_length() - 1
                if k in whole:
                    reduced ^= whole[k]
                elif k in residual:
                    reduced ^= residual[k]
                else:
                    residual[k] = reduced
                    break
        assert len(residual) == len(u.mons) - len(separate)
        assert all(inside(embed(x), whole) for x in separate.values())
        print("extension", label, profile, v.profile(whole), flush=True)


if __name__ == "__main__":
    for B in (1, 2, 3, 4):
        panel(B, 2, 2, 180 + B)
    panel(3, 2, 2, 902, True)
    panel(5, 2, 1, 121, False, [1, 2, 3, 1, 2])
    panel(5, 2, 1, 122, True, [1, 2, 3, 1, 2])
    panel(4, 2, 1, 120, False, [1, 2, 3, 3])
    panel(4, 2, 1, 120, False, [1, 2, 3, 3], True)
    linked()
