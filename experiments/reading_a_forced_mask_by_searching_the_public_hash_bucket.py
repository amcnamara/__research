"""Exact occupation and query costs for the forced-mask experiment.

The bucket law enumerator is a small-instance check only.  The section
reader acts directly on public signed offsets and the uniform body layout.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from passive_histories_on_a_public_noise_verifier import (HashBody, affine_response,
                                                        parity, read_source)
from undoing_a_slow_reader_on_the_forced_history_distribution import counts, rows, code


def solve(n, equations):
    """Low bit constant. Return the zero-free-variable section and rank."""
    pivots = {}
    for a in equations:
        while a > 1:
            i = a.bit_length()-1
            if i not in pivots:
                pivots[i] = a
                break
            a ^= pivots[i]
        if a == 1:
            return None
    x = 1
    for i, a in sorted(pivots.items()):
        x |= parity(x & a) << i
    assert x < (2 << n)
    return x >> 1, len(pivots)


def parse(p, arms):
    """Receive only a blank template and ordered rows."""
    assert not p.source and arms[0][p.mark:] == arms[1][p.mark:]
    h = tuple(a-1 for i, a, _ in arms[0][:p.prefix])
    assert all(arms[y][:p.mark] == tuple((i, a+1, a+1)
               for i, a in enumerate((*h, y))) for y in (0, 1))

    def num(i, r):
        return sum(h[i+j] << j for j in range(r))
    w, k = p.width_bits, p.names+1
    m = num(0, w) if num(w, w) >= 4 else 0
    tests = tuple(num(2*w+k*j, k) for j in range(m))
    groups = {}
    for clause in read_source(p, arms[0]):
        xyz = tuple(map(abs, clause))
        groups.setdefault(xyz, set(range(8))).remove(
            sum((v < 0) << i for i, v in enumerate(clause)))
    return groups, tests, h, num(p.start, p.D)


def relaxation(groups):
    for names, good in groups.items():
        for linear in range(1, 8):
            bits = {parity(linear & y) for y in good}
            if not good:
                yield 1
                return
            if len(bits) == 1:
                yield bits.pop()+sum(1 << j for i, j in enumerate(names) if linear >> i & 1)


def ball_rows(k, center):
    for xyz in combinations(range(1, k+1), 3):
        c = sum((center >> (j-1) & 1) << i for i, j in enumerate(xyz))
        for y in range(8):
            if (c ^ y).bit_count() >= 2:
                yield tuple(-j if y >> i & 1 else j for i, j in enumerate(xyz))


def sections(p, arms):
    """Detect a translated radius-one ball on any subset of public names."""
    groups, tests, h, mask = parse(p, arms)
    names = sorted({j for xyz in groups for j in xyz})
    if len(names) < 3 or set(combinations(names, 3)) != set(groups):
        raise ValueError
    center = {}
    for xyz, good in groups.items():
        c = sum((sum(y >> i & 1 for y in good) > 2) << i for i in range(3))
        if good != {c, c ^ 1, c ^ 2, c ^ 4}:
            raise ValueError
        for i, j in enumerate(xyz):
            if center.setdefault(j, c >> i & 1) != c >> i & 1:
                raise ValueError
    for flip in [None] + names:
        pins = tuple((1 << j) + (center[j] ^ (j == flip)) for j in names)
        result = solve(p.names, pins + tests)
        if result:
            x = result[0]
            b = h[-1] ^ parity(mask & p.field.tag(x, p.t))
            return x, b, p.complete(h, b, [x])
    return None


def amplified(x, y, cap):
    # Two amplitudes in units of 1/sqrt(y). Mix a plain draw and a
    # uniformly stopped amplitude amplification with the same last test.
    assert 0 <= x <= y and cap >= 1
    f = F(x, y) if y else F(0)
    good = bad = 1
    value = 0
    for _ in range(cap):
        assert f*good**2 + (1-f)*bad**2 == 1
        value += f*good**2
        mean = bad*(1-f) - good*f
        good, bad = 2*mean+good, 2*mean-bad
    return (f+value/cap)/2


def ranks(m, r, i):
    return prod(((1 << m)-(1 << j))*((1 << r)-(1 << j))
                for j in range(i)) // prod((1 << i)-(1 << j) for j in range(i))


def exact(truth, words):
    """Use all 2^34 seed valuations. Masks of both signs have equal weight."""
    p = HashBody(3, rows(truth))
    law = counts(words)
    r = len(words).bit_length()-1
    sizes, expected = Counter(), Counter()
    for bucket, mass in law.items():
        sizes[len(bucket)] += mass
    for m in range(8):
        for i in range(min(m, r)+1):
            weight = F(9 if not m else 1, 16) * F(ranks(m, r, i), 1 << (m*r))
            expected[1 << (r-i)] += weight * F(1 << i, 1 << m)
            expected[0] += weight * (1 - F(1 << i, 1 << m))
    assert sizes == expected
    schedule = []
    for bucket, mass in law.items():
        hits = set(truth).intersection(bucket)
        x, y = len(hits), len(bucket)
        assert hits == {w for w in bucket if p.verified(w)}
        force = sum(bool(x) and len({parity(code(w) & h) for w in hits}) == 1
                    for h in range(1024))
        assert force == (1024 >> (x-1) if x else 0)
        schedule.append((mass, F(force, 1024), x, y))
    den = sum(w*f for w, f, x, y in schedule)
    print(f"M={len(truth)} N={len(words)} P(force)={den} supports={len(law)}")
    for cap in [1, 2, 4]:
        joint = sum(w*f*amplified(x, y, cap) for w, f, x, y in schedule)
        raw = sum(w*amplified(x, y, cap) for w, f, x, y in schedule)
        pre = amplified(len(truth), len(words), cap)
        assert raw >= joint
        if len(truth) == len(words):
            assert joint == den
        print(f"L={cap} forced={float(joint/den):.9f} all={float(raw):.9f} "
              f"before={float(pre):.9f}")
    return den


def hidden():
    checks = 0
    for y in range(1, 65):
        for a in range(y//2+1):
            b = y-a
            for k in range(1, y+1):
                p, q = (F(comb(size, k), comb(y, k)) for size in (a, b))
                assert p*b <= q*a
                assert ((p/a if a else 0) + q/b)*y <= 4*(p+q)
                assert p <= F(a, y)
                checks += 1
    print("hidden class comparisons", checks)


def original(n, k, center, affine=False):
    source = rows((0, 3, 5, 6)) if affine else tuple(ball_rows(k, center))
    p, blank = HashBody(n, source), HashBody(n, ())
    assert p.n == blank.n
    verified = dead = 0
    for tests in [(), (2,), (3,), (2, 2), (2, 3), (1,), (6, 3, 8),
                  tuple((2 << j) + (center >> j & 1) for j in range(n))]:
        signs = []
        for z in range(2):
            h = p.history(len(tests), 4, tests+(0,)*(p.q-1-len(tests)), 2, z)
            arms = public_rows(p, None, h)
            groups, actual, history, mask = parse(blank, arms)
            assert actual == tests and history == h and mask == 2
            rank = solve(n, relaxation(groups))[1]
            assert rank == int(affine)
            ans = affine_response(blank, arms) if affine else sections(blank, arms)
            live = {w for w in range(1 << n) if p.verified(w)
                    and not any(parity(row & (2*w+1)) for row in tests)}
            if not live:
                assert ans is None
                dead += 1
                continue
            x, b, full = ans
            assert x in live
            assert verify(p, h, b, arms[b], full)
            assert not verify(p, h, 1-b, arms[1-b], full)
            signs.append(b)
            verified += 1
        assert not signs or sorted(signs) == [0, 1]
    print(f"signed {n=} {k=} {center=} {affine=} names={p.n} "
          f"active={len(p.base)} {verified=} {dead=}")


def rare_schedule():
    """A singleton in 36 bits. Rank probabilities are exact. Only the
    trigonometric success display uses floating point.
    """
    from math import asin, sin, sqrt
    r, q = 36, 64
    widths = [F(q-4, q*q)]*q
    widths[0] += F(4, q)
    p = sum(w/(1 << m) for m, w in enumerate(widths))
    assert sum(widths) == 1
    for m, cap, trigger in [(13, 1 << 12, F(1)), (7, 1 << 15, F(1, 512))]:
        # The announced cap is paid even if the rank computation finds
        # no relaxed solution. X=1 fixes the constants but not the rank.
        active = widths[m]*trigger
        conditioned = active / (1 << m) / p
        masses = [F(ranks(m, r, i), 1 << (m*r)) for i in range(m+1)]
        assert sum(masses) == 1
        mean = 0
        for i, mass in enumerate(masses):
            density = 2.0**(i-r)
            t = asin(sqrt(density))
            mean += float(mass)*(density/2 + .25 - sin(4*cap*t)/(8*cap*sin(2*t)))
        print(f"rare {m=} {cap=} active|F={float(conditioned):.9g} "
              f"score={float(conditioned)*mean:.9g} all={float(active)*mean/(1<<m):.9g} "
              f"cap|F={float(conditioned*cap):.9g} all-cap={float(active*cap):.9g}")
        assert (active*cap > 1) == (m == 13) and conditioned*cap < 1


if __name__ == "__main__":
    even = (0, 3, 5, 6)
    exact(even, even)
    p0 = exact((1, 2, 4), tuple(range(8)))
    assert p0 == exact((1, 2, 4), (1, 2, 4, 7)) == F(33358591, 134217728)
    exact((0, 1, 2, 4), tuple(range(8)))
    hidden()
    original(3, 3, 0, True)
    original(3, 3, 0)
    original(6, 4, 9)
    rare_schedule()
