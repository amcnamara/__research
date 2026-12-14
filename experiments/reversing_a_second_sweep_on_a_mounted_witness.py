"""Two visits per source bit. All terminal probabilities by exact arithmetic.

Pass --physical to score every terminal word on the archived writer files.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, bad, source, words
from sampling_a_prefix_through_shared_coherent_memory import original_scores


def echo(n):
    # A deliberately noncommuting first pass followed by its inverse.
    # Keeping the intermediate label dephases all merged paths.
    def run(a, backward, noisy):
        for j in (reversed(range(n)) if backward else range(n)):
            out = Counter()
            for x, w in a.items():
                sign = (-1)**(sum(x[:j])+(j+2 < n and x[-1]*x[-2]))
                p, q = (3, 4) if j % 2 else (5, 12)
                if backward:
                    q = -q
                out[x] += w*(p*p if noisy else p)
                y = x[:j]+(1-x[j],)+x[j+1:]
                out[y] += w*(q*q if noisy else q*sign*(-1)**x[j])
            a = out
        return a
    for a in ({(0,)*n: 1}, dict.fromkeys(words(n), 1)):
        u = run(a, False, False)
        w = run(u, True, False)
        b = run({x: v*v for x, v in u.items()}, True, True)
        assert all(w[x] == a.get(x, 0)*65**n for x in w)
        assert sum(v*v for v in w.values()) == sum(b.values())
        mass = F(b[(0,)*n], sum(b.values()))
        if len(a) == 1:
            assert mass == F((3**4+4**4)*(5**4+12**4), 65**4)**(n//2)
        print("echo", n, len(a), "clean and dephased zero", F(1, len(a)), float(mass))


def rotate(k, old, new, first):
    p, q = (3, 4) if first else (5, 12)
    return p if old == new else (1-2*old)*q*(-1)**(k % 3 == 1)


def compare(rows, n):
    # Use the actual signed clauses at every context. Gate denominators 5 and 13.
    @cache
    def gate(j, l, tail, b, c, first):
        x = (l,)*j+(0,)+tail if first else tail+(0,)+(l,)*(n-j-1)
        return rotate(len(bad(rows, x)), b, c, first)

    initial = {x: (-1)**(len(bad(rows, x)) % 3 == 2) for x in words(n)}

    def sweep(state, first, noisy=False):
        for j in range(n):
            out = Counter()
            for x, w in state.items():
                l = sum(x[:j] if first else x[j+1:]) % 2
                tail = x[j+1:] if first else x[:j]
                for c in (0, 1):
                    a = gate(j, l, tail, x[j], c, first)
                    out[x[:j]+(c,)+x[j+1:]] += w*(a*a if noisy else a)
            state = out
        return state

    middle = sweep(initial, True)
    actual = sweep(middle, False)
    dephased = sweep({x: w*w for x, w in middle.items()}, False, True)
    aux = {(x, 0, r): v for x, v in initial.items() for r in (0, 1)}
    for j in range(n):
        out = Counter()
        for (x, l, r), v in aux.items():
            for t, c in words(2):
                a = gate(j, l, x[j+1:], x[j], t, True)
                b = gate(j, r^t, x[:j], t, c, False)
                out[x[:j]+(c,)+x[j+1:], l^t, r^t] += v*a*b
        aux = out
    d = 2**n*65**(2*n)
    assert sum(v*v for v in actual.values()) == sum(dephased.values()) == d
    assert sum(v*v for v in aux.values()) == 2*d
    assert all(actual[x] == aux[x, 0, 0]+aux[x, 1, 0] for x in actual)

    # Reverse the auxiliary computation from a fixed whole output word.
    # Start left uniform and right zero. Project onto the opposite boundary.
    # The integer vectors here omit sqrt(2) and gate denominators.
    def reverse(y):
        def norm(v):
            return sum(u*u for u in v.values())

        def draw(j, suffix, v):
            if j < 0:
                a = v[0, 0]+v[0, 1]
                assert a*a <= 2*norm(v)
                yield suffix, a
                return
            branches = []
            for b in range(2):
                w = Counter()
                for l, r in words(2):
                    for mid in range(2):
                        w[l, r] += (v[l^mid, r^mid]*gate(j, l, suffix, b, mid, True)
                                    *gate(j, r^mid, y[:j], mid, y[j], False))
                branches.append(w)
            assert sum(map(norm, branches)) == 65**2*norm(v)
            for b in range(2):
                yield from draw(j-1, (b,)+suffix, branches[b])

        row = dict(draw(n-1, (), {(l, r): int(r == 0) for l, r in words(2)}))
        # Reverse acceptance = sum of squares / (4 * 65^(2*n)).
        assert sum(a*a for a in row.values()) == 65**(2*n)
        assert sum(row[x]*a for x, a in initial.items()) == actual[y]
        return row

    checks = list(actual) if n == 6 else [x for x in actual if not bad(rows, x)]
    for y in checks:
        reverse(y)
    dist, dep, probe = {}, {}, {}
    for x, v in actual.items():
        dist[x], dep[x] = F(v*v, d), F(dephased[x], d)
        probe[x] = F(sum(aux[x, l, r]**2 for l, r in words(2)), 2*d)
        assert 4*probe[x] >= dist[x]
    return actual, dist, dep, probe


# Four group coordinates. The first two count disagreements with
# the public gauge separately on both shores, reduced modulo three.
GROUP = tuple(product(range(3), range(3), range(2), range(2)))
ZERO = (0, 0, 0, 0)


@cache
def delta(j, v):
    flip = v ^ (j % 2) ^ (j % 3 == 0)
    return (flip*(1-j%2), flip*(j%2), v*(j == 0), v*(j == 1))


@cache
def add(x, y, direction=1):
    return ((x[0]+direction*y[0]) % 3, (x[1]+direction*y[1]) % 3,
            x[2]^y[2], x[3]^y[3])


@cache
def price(m, mode, key):
    a, b, x0, x1 = key
    k = m*(a+b)-2*a*b
    if mode == "none":
        # The unperturbed first edge requires equality.
        k += 1 - 2*(x0^x1)
    return (k+2*(mode != "both")*(1-x0)) % 3


def amplitudes(m, mode):
    """The independent signed transfer with two guessed boundary values."""
    n = 2*m
    pre = {b: [ZERO] for b in (0, 1)}
    end = {b: [ZERO]*(n+1) for b in (0, 1)}
    for b in (0, 1):
        for j in range(n):
            pre[b].append(add(pre[b][-1], delta(j, b)))
        for j in reversed(range(n)):
            end[b][j] = add(end[b][j+1], delta(j, b))

    @cache
    def a(j, l, tail, old, mid):
        y = add(add(pre[l][j], delta(j, 0)), tail)
        return rotate(price(m, mode, y), old, mid, True)

    @cache
    def b(j, r, prefix, mid, new):
        y = add(add(prefix, delta(j, 0)), end[r][j+1])
        return rotate(price(m, mode, y), mid, new, False)

    def run(y):
        table = {(key, 0, r): (-1)**(price(m, mode, key) == 2)
                 for key in GROUP for r in (0, 1)}
        prefix = ZERO
        for j, new in enumerate(y):
            fresh = Counter()
            for (key, l, r), v in table.items():
                for old, mid in words(2):
                    tail = add(key, delta(j, old), -1)
                    w = a(j, l, tail, old, mid)*b(j, r^mid, prefix, mid, new)
                    fresh[tail, l^mid, r^mid] += v*w
            table = fresh
            prefix = add(prefix, delta(j, new))
        amp = table[ZERO, 0, 0]+table[ZERO, 1, 0]
        raw = sum(table[ZERO, l, r]**2 for l, r in words(2))
        return amp, raw

    return run


def sharp(k):
    # Two k-bit halves. Create Bell pairs left to right, undo right to left.
    # Guessed right half r and middle left half b fully determine y's first half.
    d = 2**k
    projected, raw = Counter(), Counter()
    for b, r, c in product(range(d), repeat=3):
        y = b^r, c
        t = (-1)**((b & c).bit_count())
        raw[y] += t*t
        if r^b == 0:
            projected[y] += t
    assert all(v == d for v in raw.values()) and len(raw) == d*d
    assert projected[0, 0] == d and sum(v*v for v in projected.values()) == d*d
    print("sharp", d, "per register, success", F(raw[0, 0], sum(raw.values())))


def signs():
    # The first bit controls a Walsh on the other two, then receives H.
    # Scale real amplitudes by 2 before the final control Hadamard.
    for f, g in product(product((-1, 1), repeat=4), repeat=2):
        values = [sum(g[y]*(-1)**((x & y).bit_count()) for y in range(4))
                  for x in range(4)]
        phi = F(sum(f[x]*values[x] for x in range(4)), 8)
        amp = {(c, x): 2*f[x]+(-1)**c*values[x] for c, x in words_control()}
        assert sum(v*v for v in amp.values()) == 64
        assert F(sum(amp[0, x]**2 for x in range(4)), 64) == (1+phi)/2
        for c, x in words_control():
            assert amp[c, x]**2 <= 2*(4+values[x]**2)
    print("256 clean controlled sign pairs")


def words_control():
    return product(range(2), range(4))


def main(physical):
    echo(6)
    for k in (1, 3, 5):
        sharp(k)
    signs()
    for n in (6, 10):
        for mode in CASES:
            rows = source(n//2, mode)
            actual, dist, dep, probe = compare(rows, n)
            costs = (original_scores(rows, mode, n) if n == 6 and physical
                     else {x: len(bad(rows, x)) for x in words(n)})
            allowed = [x for x, v in costs.items() if not v]
            alt = amplitudes(n//2, mode)
            check = list(actual) if n == 6 else list(dict.fromkeys([*allowed, (0,)*n, (1,)*n]))
            for y in check:
                amplitude, unread = alt(y)
                assert amplitude == actual[y]
                assert F(unread, 2**(n+1)*65**(2*n)) == probe[y]
            print(n, mode, "clean / observed middle / unread summaries", *[
                float(sum(law[x] for x in allowed)) for law in (dist, dep, probe)],
                "amplitudes", len(check), flush=True)


if __name__ == "__main__":
    main("--physical" in sys.argv)
