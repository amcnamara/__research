"""Exact finite controls for one verifier against all padded clocks.

Run directly. The small census enumerates NP predicates by truth tables.
It does not assume or implement an E = NE simulator. A private row of
transitions is used only in the explicitly labelled query test.
"""
from itertools import combinations, product


def enc(v):
    return "1" * len(v) + "0" + v


def integer(k):
    assert k > 0
    return enc(format(k, "b"))


def head(program, k):
    return enc(program) + integer(k)


def take(x):
    j = x.index("0")
    if len(x) < 2 * j + 1:
        raise ValueError("truncated")
    return x[j + 1:2 * j + 1], x[2 * j + 1:]


def read_int(x):
    b, rest = take(x)
    if not b.startswith("1"):
        raise ValueError("noncanonical positive integer")
    return int(b, 2), rest


def parse(x):
    program, rest = take(x)
    k, u = read_int(rest)
    return head(program, k), k, u


def width(a, b, k, n):
    return a * k * (n.bit_length() - 1) // b


def compress(x, a, b):
    h, k, u = parse(x)
    f = min(len(u), width(a, b, k, len(x)))
    if "1" in u[:len(u) - f]:
        raise ValueError("nonzero padding")
    return h + integer(len(x)) + u[len(u) - f:]


def expand(y, a, b, index=0):
    h, k, rest = parse(y)
    n, v = read_int(rest)
    if k <= index or n < len(h) or len(v) != min(n - len(h), width(a, b, k, n)):
        raise ValueError("wrong slice or tail")
    # Allocation on a valid compressed input belongs to the slice budget.
    return h + "0" * (n - len(h) - len(v)) + v


def packing_j(a, b, k, m):
    w = b + a * k
    j = (b * (m + 1) + w - 1) // w
    assert j + a * k * j // b >= m + 1
    assert w * (k * j) <= k * b * m + k * (b + w)
    assert a * (k * b) < b * w
    return j


def encode_word(source, h, a, b):
    """Increase j for finitely many small inputs where the header does not fit."""
    _, k, u = parse(h)
    assert not u
    j0 = j = packing_j(a, b, k, len(source))
    while (1 << j) < len(h) + a * k * j // b:
        j += 1
    f = a * k * j // b
    z = (source + "1").ljust(j + f, "0")
    n = (1 << j) + int(z[:j], 2)
    assert width(a, b, k, n) == f
    x = h + "0" * (n - len(h) - f) + z[j:]
    assert len(x) == n
    return x, j == j0


def decode_word(x, a, b):
    _, k, u = parse(x)
    n = len(x)
    f = width(a, b, k, n)
    if f > len(u) or "1" in u[:len(u) - f]:
        raise ValueError("invalid padding")
    z = (format(n, "b")[1:] + x[n - f:]).rstrip("0")
    if not z:
        raise ValueError("missing end marker")
    return z[:-1]


def scheduled(h, ordinal):
    return 4 * (((ordinal + len(h) + 1) << len(h)) + int(h[::-1], 2)) + 3


def schedule_owner(n):
    if n % 4 != 3:
        raise ValueError("off schedule")
    h, _, _ = parse(format(n // 4, "b")[::-1])
    ordinal = (n // 4 >> len(h)) - len(h) - 1
    if ordinal < 0 or scheduled(h, ordinal) != n:
        raise ValueError("off schedule")
    return h, ordinal


def all_bits(n):
    return map("".join, product("01", repeat=n))


def fails(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("accepted malformed input")


def round_trips():
    packed = asymptotic = legal = rejected = tested = 0
    scheduled_names = set()
    for p in ("", "0", "101", "0011"):
        for k in (1, 2, 3, 7, 32):
            h = head(p, k)
            for t in range(19):
                n = scheduled(h, t)
                assert n > len(h) and n not in scheduled_names
                assert schedule_owner(n) == (h, t)
                scheduled_names.add(n)
            for a, b in ((1, 9), (2, 3), (1, 1), (7, 2)):
                for m in range(10):
                    for source in all_bits(m):
                        x, first = encode_word(source, h, a, b)
                        assert decode_word(x, a, b) == source
                        y = compress(x, a, b)
                        assert expand(y, a, b, k - 1) == x
                        fails(expand, y, a, b, k)
                        packed += 1
                        asymptotic += int(first)
                for m in range(8):
                    for u in all_bits(m):
                        x = h + u
                        f = width(a, b, k, len(x))
                        if "1" in u[:max(0, m-f)]:
                            fails(compress, x, a, b)
                            rejected += 1
                        else:
                            assert expand(compress(x, a, b), a, b) == x
                            legal += 1
    for a, b, k, m in product(range(1, 12), range(1, 14),
                              (1, 6, 97, 1 << 407), (0, 1, 13, 295, 1 << 101)):
        packing_j(a, b, k, m)
        tested += 1
    # Guard binary magnitudes before allocating an explicitly expanded tail.
    failures = ("", "1", enc("0") + enc(""), enc("10") + enc("01"),
                enc("101") + "1101")
    for broken in failures:
        fails(parse, broken)
    h = head("00001", 1 << 4096)
    x = h + "100010"
    assert expand(compress(x, 1, 2), 1, 2) == x
    fails(expand, h + integer(1 << 8192), 1, 2)
    # Dropping the actual length identifies different source words.
    h = head("1", 1)
    x, _ = encode_word("00000001", h, 1, 16)
    y, _ = encode_word("10000001", h, 1, 16)
    assert x != y and compress(x, 1, 16) != compress(y, 1, 16)
    assert width(1, 16, 1, len(x)) == width(1, 16, 1, len(y)) == 0
    print("packing", packed, "with first j", asymptotic,
          "clock inequalities", tested, "legal tails", legal, "rejected", rejected,
          "one-header lengths", len(scheduled_names))

def census():
    """Queries may specify ranks, counts and bit positions, never the target."""
    cells = tuple(all_bits(3))
    h = head("01", 2)
    table_rounds = reconstructed = above = 0
    for flags in product((False, True), repeat=len(cells)):
        for admission in (cells, ("000", "010", "101", "111")):
            # Each positive has multiple accepting certificates.
            pairs = {(h + x, w) for x, bit in zip(cells, flags)
                     for w in ("10", "11") if bit and x in admission}
            yes = tuple(sorted({x for x, _ in pairs}))

            def query(size, rank=None, col=None, *, yes=yes):
                solutions = combinations(yes, size)
                return any(rank is None or z[rank][col] == "1" for z in solutions)

            for cap in range(1, 10):
                table_rounds += 1
                count = next((i - 1 for i in range(1, cap+1) if not query(i)), cap)
                if count == cap:
                    guesses = {h + z for z in cells}
                    assert len(guesses.intersection(yes)) >= cap
                    above += 1
                else:
                    guessed = ["".join(str(int(query(count, r, j)))
                                       for j in range(len(h)+3))
                               for r in range(count)]
                    assert tuple(guessed) == yes
                    guesses = set(guessed)
                    reconstructed += 1
                assert all(x in guesses for x in yes)
                for z in admission:
                    if (h + z in guesses) != (h + z in yes):
                        assert count == cap and h + z in guesses
    # Rank questions on lists SHORTER than the census can give spurious words.
    alternatives = ("01", "10")
    fake = "".join(str(int(any(u[j] == "1" for u in alternatives))) for j in (0, 1))
    assert fake == "11" and fake not in alternatives
    print("census cases", table_rounds, "exact", reconstructed,
          "whole length", above, "premature rank answers fabricate", fake)


def slow_language():
    """Fixed finite row predicates, real earlier errors and delayed observation."""
    # Each competitor has a unique wrong residue against its own row.
    def row(i, m):
        return ((m * (2*i+1)) ^ i).bit_count() & 1

    def rival(i, m):
        return row(i, m) ^ (m % 7 == (3*i + 1) % 7)

    def finished(i, m):
        return m + i*i + 3

    stages, retired = [], []
    i = first = 0
    for n in range(4096):
        stages.append(i)
        for m in range(first, n+1):
            if finished(i, m) <= n and row(i, m) != rival(i, m):
                retired.append((i, m))
                i, first = i+1, n+1
                break
    assert len(retired) > 15
    for i, m in retired:
        assert stages[m] == i and row(stages[m], m) != rival(i, m)
    print("retirements on 4096 lengths", len(retired),
          "last rival and preserved error length", retired[-1])


def delay_and_forgery():
    """One private transition bit each step. Prove the outcome on the SAME x."""
    skipped = tests = paid = 0
    for pad, sign in product((0, 1, 17, 29), (0, 1)):
        x = head(str(sign), 3) + "0" * pad
        n = len(x)
        length = n + 2
        steps = length**3
        cap = length**2
        # In the transparent control the program returns its coded bit
        # after the delay. The bit is also directly recoverable from x.
        assert take(x)[0] == str(sign) and cap < steps
        # Changing only the length being simulated flips the required answer.
        opposite_shorter = 1 - ((n-1) % 2)
        assert opposite_shorter == n % 2
        # Private table, accumulator initialized to the coded bit.
        real = bytearray(steps)
        history = bytearray([sign]) * (steps+1)

        def checks(row, claim, limit, *, sign=sign, n=n, steps=steps):
            state = claim[0]
            assert state == sign
            path = []
            j = (claim[-1] + n) % steps
            for _ in range(limit):
                path.append(j)
                if claim[j] ^ row[j] != claim[j+1]:
                    return False, path
                j = (j + 3 + row[j] + claim[j+1]) % steps
            return True, path

        ok, probes = checks(real, history, cap)
        assert ok
        changed = min(set(range(steps)) - set(probes))
        altered = real.copy()
        altered[changed] ^= 1
        # Same certificate and every adaptive query, but opposite true bit.
        assert checks(altered, history, cap) == (True, probes)
        state = sign
        bad = []
        for j, bit in enumerate(altered):
            state ^= bit
            if history[j] ^ bit != history[j+1]:
                bad.append(j)
        assert state != history[-1] and bad == [changed]
        tests += 1
        paid += steps
        skipped += steps - len(set(probes))
    print("same-input private-transition replays", tests, "steps", paid,
          "positions unread", skipped)


if __name__ == "__main__":
    round_trips()
    census()
    slow_language()
    delay_and_forgery()
