"""Compare the same verified hash-bucket schedules across hidden set sizes.

Rank, occupation, trigger probabilities and both expected cap prices are
rational. Only scores for the large comparison use trigonometry.
"""
from fractions import Fraction as F
from functools import cache
from math import asin, comb, sin, sqrt

from reading_a_forced_mask_by_searching_the_public_hash_bucket import (
    HashBody, amplified, ball_rows, parity, parse, public_rows, ranks,
    relaxation, sections, solve, verify,
)


@cache
def bucket_law(q, n):
    assert q >= n+2 and q & (q-1) == 0
    records = []
    for m in range(q):
        width = F(q-4, q*q)+(0 if m else F(4, q))
        total = 0
        for i in range(min(n, m)+1):
            rate = F(ranks(m, n, i), 1 << (n*m))
            total += rate
            live = F(1, 1 << (m-i))
            records.append((m, 1 << (n-i), width*rate*live))
            if live < 1:
                records.append((m, 0, width*rate*(1-live)))
        assert total == 1
    assert sum(p for m, y, p in records) == 1
    return records


@cache
def occupancy(n, y, count):
    assert 1 <= count <= max(3, n.bit_length()**2-1)
    size = 1 << n
    total = comb(size, count)
    law = []
    for x in range(max(0, count+y-size), min(y, count)+1):
        p = F(comb(y, x)*comb(size-y, count-x), total)
        # Up to t distinct tags are linearly independent. Their affine
        # span has size 2^(x-1). Both polarities have equal force weight.
        law.append((x, p, F(1, 1 << (x-1)) if x else 0))
    assert sum(p for _, p, _ in law) == 1
    assert sum(p*x for x, p, _ in law) == F(count*y, size)
    if count*y <= size and y:
        assert sum(p for x, p, _ in law if x == 1) >= F(count*y, 3*size)
    return law


@cache
def success(x, y, cap):
    if not x or x == y:
        return int(x > 0)
    d = x/y
    theta = asin(sqrt(d))
    score = d/2+.25-sin(4*cap*theta)/(8*cap*sin(2*theta))
    if cap <= 128:
        value = amplified(x, y, cap)
        assert abs(float(value)-score) < 1.e-12
        return value
    return score


def evaluate(q, n, count, tuned=None):
    # In addition to the universal policy compare spending q on just
    # one width. Charge its cap even if the hash is inconsistent.
    force = work = paid = joint = ordinary = 0
    for m, y, mass in bucket_law(q, n):
        if tuned is None:
            cap = 1 << (y.bit_length()//2)
            coin = F(int(y > 0), cap)
        else:
            width = (q*tuned).bit_length()-1
            cap = 1 << ((n-width+1)//2)
            coin = F(q, cap) if width == m else 0
        assert 0 <= coin <= 1
        work += mass*coin*cap
        for x, rate, weight in occupancy(n, y, count):
            force += mass*rate*weight
            paid += mass*rate*weight*cap*coin
            if x and coin:
                trial = mass*rate*coin*success(x, y, cap)
                joint += trial*weight
                ordinary += trial
    assert F(3, 32*q) <= force <= F(18, q) and work <= 1
    assert 0 < joint <= ordinary and joint <= force
    if n <= 14:
        assert isinstance(joint, F)
    if tuned is None:
        assert paid == force
    print(f"n={n} M={count} tune={tuned or 'all'} force={float(force):.8f} "
          f"A={float(paid/force):.8f} B={float(work):.8f} "
          f"score={float(joint/force):.9g} ordinary={float(ordinary):.9g}")
    return paid/force, joint/force


def posterior():
    checked = 0
    for n in range(1, 7):
        size = 1 << n
        for i in range(n+1):
            y = size >> i
            for count in range(1, size+1):
                w = [comb(y, x)*comb(size-y, count-x) for x in range(1, min(count,y)+1)]
                for a in range(0, y//2+1):
                    b = y-a
                    f = [F(comb(a, x)+comb(b, x), comb(y, x)) for x in range(1, y+1)]
                    assert all(u >= v for u, v in zip(f, f[1:]))
                    den = sum(u*v for u, v in zip(w, f))
                    if not den:
                        continue
                    mean = sum(x*u*v for x, (u, v) in enumerate(zip(w, f), 1))/den
                    assert mean <= F(count*y, size)+1
                    for color in [a, b]:
                        if not color:
                            continue
                        numerator = sum(comb(color-1, x-1)*comb(size-y, count-x)
                                        for x in range(1, min(count,y)+1))
                        assert numerator*y <= den*2*mean
                    checked += 1
    print("positive posteriors", checked)



def active():
    # A marked branch can stop, so the query distributions differ.
    # Alternate Grover steps with coherent verification of a 3/5
    # amplitude fraction. A live mark then retains 4/5, a miss is intact.
    total = changed = 0
    for a in range(11):
        r = 1 << a
        y = r*r
        cap = (r+3)//4
        good = bad = F(1)
        halted = cost = drift = 0
        for j in range(cap):
            live = (good**2+(y-1)*bad**2)/y
            assert halted+live == 1
            cost += live
            drift += halted+((good-1)**2+(y-1)*(bad-1)**2)/y
            if j % 2:
                halted += F(9, 25)*good**2/y
                good *= F(4, 5)
            else:
                center = ((y-1)*bad-good)/y
                good, bad = 2*center+good, 2*center-bad
        assert 4*drift <= cap <= 4*cost
        changed += cost < cap
        total += 1
    assert changed > 0
    print(f"early stopping {total=} {changed=}")


def physical():
    n = 6
    p = HashBody(n, tuple(ball_rows(4, 9)))
    blank = HashBody(n, ())
    checked = dead = 0
    for rows in [(), (2,), (3,), (2, 2), (2, 3), (1,), (6, 3, 8),
                 tuple((2 << j)+(9 >> j & 1) for j in range(n)),
                 (2, 4, 8, 16)]:
        signs = []
        for z in range(2):
            h = p.history(len(rows), 4, rows+(0,)*(p.q-1-len(rows)), 2, z)
            arms = public_rows(p, None, h)
            groups, tests, received, mask = parse(blank, arms)
            assert tests == rows and received == h and mask == 2
            uniform = solve(n, tuple(relaxation(groups))+tests)
            relaxed = [x for x in range(1 << n) if not any(
                parity((2*x+1) & row) for row in tests)]
            assert len(relaxed) == (0 if uniform is None else 1 << (n-uniform[1]))
            true = [x for x in relaxed if p.verified(x)]
            ans = sections(blank, arms)
            if not true:
                dead += 1
                assert ans is None
                continue
            x, b, full = ans
            assert x in true and verify(p, h, b, arms[b], full)
            assert not verify(p, h, 1-b, arms[1-b], full)
            cap = 1 << (len(relaxed).bit_length()//2)
            value = success(len(true), len(relaxed), cap)/cap
            assert 0 < value <= 1 and (value == 1) == (len(relaxed) == 1)
            signs.append(b)
            checked += 1
        assert not signs or sorted(signs) == [0, 1]
    print(f"signed {p.n=} active={len(p.base)} {checked=} {dead=}")


if __name__ == "__main__":
    posterior()
    for q, k in [(16, 4), (64, 8)]:
        for count in [1, k]:
            evaluate(q, q-2, count)
            short = evaluate(q, q-2, count, 1)
            menu = evaluate(q, q-2, count, k)
            assert menu[0] <= 1
            assert (short[0] > 1) == (count == k)
    active()
    physical()
