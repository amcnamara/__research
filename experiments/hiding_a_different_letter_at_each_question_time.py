"""One fixed 27-bit seed layout and three choices of how early to ask.

Each of 64 sampled seeds is tested with 1024 coefficient changes. The
base clauses and layout are shared with the six-bit product test.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from asking_for_a_product_row_before_and_after_the_first_reply import (
    ROWTYPES,
    N,
    Y,
    early,
    late_part,
    old,
    parity,
)

START = (0, 8, 17)
BITS = 27


def mul(u, v):
    """GF(4), with the nontrivial letter satisfying t^2 = 1+t."""
    return (u if v & 1 else 0) ^ (((u << 1) ^ (7 if u & 2 else 0)) if v & 2 else 0)


def block(a, y):
    p = y & ((1 << a)-1)
    u, w, v, z = (y >> (a+2*i) & 3 for i in range(4))
    return mul(w ^ mul(p, u), z ^ mul(p, v)) ^ (mul(u, v) & (3 >> a))


def code(y):
    return y | (block(0, y) ^ block(1, y >> 8) ^ block(2, y >> 17)) << BITS


def differences():
    """Check every nonzero shift on each constituent. Include a failure
    control holding the selector zero inside both products."""
    for a in range(3):
        n = 1 << (8+a)
        f = [block(a, i) for i in range(n)]
        bad = [block(a, i & - (1 << a)) for i in range(n)]
        cap = [0, 0]
        fail = 0
        for j in range(1, n):
            i = int(j % (1 << a) != 0)
            peak = max(Counter(f[t] ^ f[t ^ j] for t in range(n)).values())
            cap[i] = max(cap[i], peak)
            assert peak <= n//2
            if not i:
                fail = max(fail, max(Counter(bad[t] ^ bad[t ^ j] for t in range(n)).values()))
        if a == 2:
            assert fail == n
        print("shift maxima", a, n, cap, "fixed selector", fail, flush=True)


def letter(a, p, row):
    """Send the low output coefficients and the two hidden linear ones."""
    at = START[a] + a + 4
    low = row >> (BITS+1) & (3 >> a)
    linear = sum(parity((row >> (at+1)) & (j | mul(p, j) << 2))*j for j in (1, 2))
    return low, linear


def checkpoint(a, y):
    at = START[a] + a + 4
    p = y >> START[a] & ((1 << a)-1)
    v = y >> at & 3
    z = y ^ ((v | mul(p, v) << 2) << at)
    # z has zero at v. Its selector bits have already been sent.
    return p, z, v, (y >> (at-4) & 3)


def main():
    differences()
    rng = Random(2751)
    seeds = [rng.getrandbits(BITS) for _ in Y]
    assert len(set(seeds)) == 64
    # Vary the six linear bits at the three hidden positions and the
    # constant independently in each of eight random backgrounds.
    masks = [rng.getrandbits(BITS+3) for _ in range(8)]
    changes = [masks[t >> 7] ^ ((t & 1) | sum(((t >> (2*a+1)) & 3)
               << (START[a]+a+5) for a in range(3))) for t in ROWTYPES]
    assert len(set(changes)) == 1024
    base, x = old.plant(0)
    assert old.search(base) == [x]
    fixed, addresses = early(base, x, lambda y: code(seeds[y]), changes, BITS+2)
    delta = late_part(fixed)
    initial = 0
    receiver = Random(713)
    for _ in range(5):
        initial ^= receiver.getrandbits(N+1)
    for a in range(3):
        totals = Counter()
        for i, y in enumerate(seeds):
            p, z, v, u = checkpoint(a, y)
            assert z >> (START[a]+a+4) & 3 == 0
            assert z >> START[a] & ((1 << a)-1) == p
            for q in ROWTYPES:
                row = changes[q] ^ initial
                low, linear = letter(a, p, row)
                assert low < 1 << (2-a)
                actual = addresses[q*64+i]
                extra = parity(row & (1 | (x ^ code(z)) << 1))
                for loss in range(3):
                    sent = linear & (3 >> loss)
                    reply = parity((low & mul(u, v)) ^ (sent & v))
                    if sent == linear:
                        assert reply ^ extra == actual & 1
                    if sent == linear and reply == extra:
                        totals[i, loss] += 2*parity(delta[actual] & 22)
                    else:
                        totals[i, loss] += 1
        assert all(totals[i, j] == 1024+(512 >> j) for i, j in product(Y, range(3)))
        print("early", a, "question", 4-a, "late", 26-a, "actual",
              [Fraction(totals[0, j], 2048) for j in range(3)], "matched 1/2")


if __name__ == "__main__":
    main()
