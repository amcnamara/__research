"""Exact finite controls for adaptive padding, compact residues and delayed advice.

Standard library.  All length computations on huge scales use logarithms
with exact integer ceilings.  The bit tests are explicit finite tables.
They do not evaluate an infinite oracle or assert a class separation.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_padded_clock_diagonals import enc, head, take, parse, read_int, integer


def ceil_log(x):
    assert x > 0
    return (x-1).bit_length()


def fixed_n(N):
    """Check every possible set of positives, including the empty set."""
    size = 1 << N
    full = (1 << size) - 1
    groups = {d: [sum(1 << y for y in range(x % d, size, d))
                  for x in range(size)]
              for d in range(1, size+1)}
    # A modulus is tested through the sets of all possible x agreeing
    # with a positive. For successive masks remove the least positive.
    left = [full]*(1 << size)
    last = 0
    for d, grp in groups.items():
        residues = [0]*(1 << size)
        for S in range(1 << size):
            if S:
                lsb = S & -S
                residues[S] = residues[S ^ lsb] | grp[lsb.bit_length()-1]
            left[S] &= residues[S]
            assert S & left[S] == S
            if d >= 2*(N*S.bit_count()+1):
                assert left[S] == S
            if left[S] != S:
                last = d
    for S, predicted in enumerate(left):
        assert predicted == S
    return size*(1 << size), last+1


def unlisted():
    cases = [fixed_n(n) for n in range(5)]
    # Every query returns yes even though the target x=0 is missing.
    N, B, x = 5, 1, 0
    upper = 2*(N*B+1)
    S = set(range(1, upper+1))
    assert x not in S and len(S) > B and max(S) < 1 << N
    assert all(any(y % d == x % d for y in S) for d in range(1, upper+1))
    assert not any(y % (upper+1) == x for y in S)
    print("residues", sum(c[0] for c in cases),
          "last needed", [c[1] for c in cases], "overflow", sorted(S))


def dictionaries():
    """Two deterministic probe orders and two possible summary bits.

    The next guess is the summary key at the first unrecorded row in
    the chosen order. Its weight is one. With threshold one the light
    case, if attained, can also be reached by further heavy guesses.
    """
    rows, key_count, r = 5, 8, 2
    menu = (tuple(range(rows)), tuple(reversed(range(rows))))
    size = key_count**rows
    cases = [Counter() for _ in range(2)]
    ambiguous = 0

    def bad(hits, known, order):
        for _ in range(r):
            bit = next((1 << x for x in order if not (known >> x) & 1), 0)
            if not bit & hits:
                return False
            known |= bit
        return True

    # All dictionary subsets are legal for each table, one true address
    # per chosen cell.  A correct key unrelated to the guessed label can
    # still affect the choice of a later query, so allow it as well.
    plans = []
    for hits in range(1 << rows):
        d = sorted(range(1 << rows), key=int.bit_count)
        need = [min(s.bit_count() for s in d if not bad(hits, s, p)) for p in menu]
        common = min(s.bit_count() for s in d
                     if not any(bad(hits, s, p) for p in menu))
        assert common >= max(need)
        plans.append((common, max(need)))
    assert plans[-1] == (4, 4) and plans[0b11011] == (2, 1)
    counts = [0, 0]
    for g in product(range(key_count), repeat=rows):
        values = []
        for bit, tally in enumerate(cases):
            hits = sum(1 << i for i, w in enumerate(g) if w == bit)
            need, single = plans[hits]
            tally[need] += 1
            values.append(need)
            ambiguous += need > single
        for L in (1, 2):
            counts[L-1] += max(values) >= L*r
    assert counts == [268, 2] and ambiguous == 14
    for L in (1, 2):
        bound = size * 2 * len(menu)**L * Fraction(2, key_count)**(r*L)
        assert 0 < counts[L-1] <= bound
    print("dictionary tables", size, "size counts", dict(sorted(cases[0].items())),
          "more than either alone", ambiguous, "no set below 2 and 4", counts)
    # Hostile same-level feedback. A one-address dictionary always
    # exists for a fixed summary, but not if that summary can read it.
    options = (set(), {0}, {1})
    for fixed in (0, 1):
        assert any(fixed in d for d in options)
    assert all((1 if 0 in d else 0) not in d for d in options)


def bound(t, variant):
    """Exact maximum of a clipped allowance through N = 2^t, squared.

    Use f=0, f(N)=2^floor(sqrt(floor(log2 N))), and a single spike.
    Include the baseline ceiling log of N+2 by taking a maximum.
    """
    from math import isqrt
    cap = t+1 if t else 2
    if variant == 1:
        cap = max(cap, 1 << isqrt(t))
    if variant == 2 and t >= 54:
        cap = max(cap, 1 << 20)
    return cap**2 + (t+1)**4


def final_t(n, variant):
    lo, hi = 0, 1
    while 16*bound(hi, variant) <= n:
        hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if 16*bound(m, variant) <= n:
            lo = m
        else:
            hi = m
    return lo


def charges():
    """Check the logarithms of envelope sizes.  s = 2^t."""
    tested = dropped = 0
    ratios = []
    for variant in range(3):
        row = []
        for exponent in (16, 25, 32, 48, 64, 72, 90, 135, 200):
            n = 1 << exponent
            last = final_t(n, variant)
            assert 16*bound(last, variant) <= n < 16*bound(last+1, variant)
            if last < exponent:
                dropped += 1
                continue
            row.append((exponent, last))
            for t in sorted(set([exponent, (last+exponent)//2, last])):
                b = bound(t, variant)
                # Log of number of bits to name all Y values, and every
                # previous dictionary at u^2 <= s by a list of true keys.
                summary = ceil_log(t)+1+bound(t-1, variant)
                past = (ceil_log(t)+ceil_log(4*n+1)+t//2
                        + bound(t//2, variant))
                assert 1 + max(summary, past) <= b <= n//16
                # One guessed batch has s=2^t queries and menu size <=2^s.
                # Its rate after charging the description and 1/2 coin.
                assert 1 + 1 + 6*t - 3*n <= -2*n
                # s*2^b fresh hits fit in 2^n distinct rows.
                assert t + b < n
                # Every pattern of at most 2^b bits can be paid once.
                assert (1 << b.bit_length()) < n
                assert b + 4 < n
                # M*q/T = 2^(n+t-(3n-1)), all-visible union exponent.
                assert n+t-(3*n-1) <= -2
                assert t < n
                tested += 1
        ratios.append(row)
    print("last exposure scales (log n, log q)", ratios)
    print("length and information comparisons", tested, "early skips", dropped)


def payload(core, k, pad, N, d, target):
    """A compact query reconstructs the program instead of copying the column."""
    h = head(enc(core)+"0"*pad, k)
    assert len(h) <= N and 0 <= target < d
    data = (enc(core) + integer(k) + integer(pad+1) + integer(N)
            + integer(d) + integer(target+1))
    p, tail = take(data)
    values = []
    for _ in range(5):
        a, tail = read_int(tail)
        values.append(a)
    clock, ell, length, divisor, res = values
    recovered = head(enc(p)+"0"*(ell-1), clock)
    assert recovered == h and length == N and not tail
    assert (divisor, res-1) == (d, target)
    return h, len(data)


def compact():
    short = direct = 0
    for core, k, pad in product(("0", "10011101"), (1, 17, 200),
                                (0, 1, 501, 8000, 10**5)):
        h = head(enc(core)+"0"*pad, k)
        for N in (len(h), len(h)+17):
            t = 8*ceil_log(N+2)
            bits = ceil_log(N+2)**2
            B = 1 << bits
            # b(t) lower bound even at zero requested allowance.
            d = 2*(N*B+1)
            new, size = payload(core, k, pad, N, d, d-1)
            assert new == h and size <= bound(t, 0)
            assert t+1 <= 9*ceil_log(N+2)
            short += size < len(h)
            direct += 1
    assert short == 36 < direct
    print("compact representations", direct, "shorter", short)


def delayed():
    """One delayed Boolean predicate with a growing root denominator.

    A finite control. The earlier error is valid at the same full input
    even after changing the later padding exponents.  One additional
    program knows the predicate and never retires.
    """
    jobs = [(head(format(i, "b"), 1+i%4), i) for i in range(8)]
    def row(n, i):
        h, _ = jobs[i]
        m = 0
        while (m+1)**(i+2) <= n:
            m += 1
        if len(h)+m > n:
            return None
        return m

    def read(i, x):
        h, k, _ = parse(x)
        assert h == jobs[i][0]
        m = row(len(x), i)
        y = x[-m:]
        steps = len(x)+1  # finite accounting convention for this test
        assert steps <= (len(x)+2)**k
        good = y.count("1") % 2 == 1
        wrong = i < 7 and len(x) % 5 == i % 5 and y == "1"*m
        return good, good ^ wrong, steps

    # Use a two-fold slowdown of the observation budget. All tested
    # errors use the full input; the limit is on observing them later.
    assigned, retired = [], []
    i = start = 0
    for n in range(4096):
        assigned.append(i)
        for m in range(start, n+1):
            if 2*(m+1) > n:
                break
            f = row(m, i)
            if f is None:
                continue
            h = jobs[i][0]
            if i == 7:
                for bitword in range(1 << f):
                    sample = h + "0"*(m-len(h)-f) + format(bitword, f"0{f}b")
                    a, b, _ = read(i, sample)
                    assert a == b
                break
            x = h + "0"*(m-len(h)-f) + "1"*f
            a, b, used = read(i, x)
            if a != b:
                assert 2*used <= n
                retired.append((i, x))
                i, start = i+1, n+1
                break
    assert i == 7
    for j, x in retired:
        assert assigned[len(x)] == j and read(j, x)[0] != read(j, x)[1]
    print("delayed exits", [(j, len(x)) for j, x in retired],
          "last agreeing header", i)


if __name__ == "__main__":
    unlisted()
    dictionaries()
    charges()
    compact()
    delayed()
