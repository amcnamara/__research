"""Finite parts of the public challenge with successive copies.

All searches use actual keys only at the check step where indicated.
No simulation at a tower length is claimed.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def addresses():
    # At an old hidden row one short reader probes twice, with the
    # second probe depending on the first one. Some probes try the
    # actual row, others a different row. Codes include the choice
    # between two strategies based on earlier true answers.
    rng = Random(70781)
    rows = tuple(range(32))
    remaining = frozenset(rng.sample(rows, 4))
    released = sorted(set(rows) - remaining)
    old = [rng.randrange(1024) for _ in rows]

    def out(p, x, h, check):
        mask, mode = p
        z = (x+mask+2*mode) % len(rows)
        a = check(z, old[z])
        j = x if a else x ^ (mask & 7)
        b = check(j, (old[j]+mode+a+sum(h)) % 1024)
        return ((x & mask).bit_count() + mode*sum(h) + a + b) % 2

    menu = tuple(product((0, 1, 2, 3, 5, 8, 13, 21), (0, 1)))
    # Here the algorithm that chooses a table may test the real table.
    # The later row selector sees only what crossed the threshold.
    for attempt in range(1, 5000):
        keys = [rng.randrange(1024) for _ in rows]
        # Make one earlier hit real on an accessible row.
        keys[released[0]] = old[released[0]]
        partial = {x: keys[x] for x in released}

        def actual(x, y):
            return keys[x] == y

        def reference(x, y):
            return partial.get(x) == y

        # Only the sum modulo 1024 is relevant. Test through a
        # 12-step transcript, not only the empty prefix.
        rates, errors = [], 0
        for p in menu:
            for j in range(13):
                v = [out(p, x, [1]*j, actual) for x in released]
                errors += sum(out(p, x, [1]*j, reference) != bit
                              for x, bit in zip(released, v))
                rates.append(sum((keys[x] >> 9) == bit for x, bit in zip(released, v)))
        if errors == 0 and min(rates) >= 8 and max(rates) <= 20:
            break
    else:
        raise AssertionError("no table")

    def collision(p, sample, rowkey, check):
        # True earlier labels are supplied, but the next label is not.
        h, answers = [], {0: set(), 1: set()}
        for x in sample:
            label = rowkey[x] >> 9
            answers[label].add(out(p, x, h, check))
            h.append(label)
        return bool(answers[0] & answers[1])

    # Use only the newly accessible positions in the reference.
    best = next(t for k in range(2, 13) for t in combinations(released, k)
                if all(collision(p, t, partial, reference) for p in menu))
    assert all(collision(p, best, keys, actual) for p in menu)
    guessed = next(iter(remaining))
    assert reference(guessed, keys[guessed]) != actual(guessed, keys[guessed])
    # Revealing even one whole hidden key would break this simulation.
    print("menu", len(menu), "release", len(released), "attempt", attempt,
          "agreements", min(rates), max(rates), "public test", best,
          "true labels", tuple(partial[x] >> 9 for x in best))


def deletion_case():
    # One unknown row of four. Exactly which code a preselected reader
    # can run matters. Count all false blank simulations at a fixed code
    # and when its sole key guess is supplied after the copy.
    hist = defaultdict(Counter)
    after = defaultdict(Counter)
    for v in product(range(4), repeat=4):
        for row in range(4):
            view = (row, v[:row], v[row+1:])
            hist[view][v[row]] += 1
            after[view, sum(v) % 4][v[row]] += 1
    # A single equality query at the missing row is blank in the
    # reference. Optimize its argument separately after seeing each
    # allowed view. Two advice bits about the full table suffice to
    # break this bound even without directly giving the missing key.
    static_errors, advised_errors = [
        sum(max(c.values()) for c in rows.values()) for rows in (hist, after)]
    assert 4**5 == 4*static_errors == advised_errors
    print("best probe", static_errors, "with checksum", advised_errors)


def prices():
    # Test the exponents in the four discarded fractions and the
    # address growth. Evaluate a few finite scales using integer
    # logarithms rather than forming the actual tables. f(N)=bitlen N.
    seen = 0
    for k in (16, 24, 36, 64, 96, 128):
        n = 1 << k
        left = n
        for t in range(k+1, k+3001):
            b = (t+3)**2 + (t+1)**2
            if left - 8*b < n//2:
                break
            left -= 8*b
            assert t < n//16
            # Union over <2^(b+1) codes, failure threshold 2^-b.
            assert 3 + 2*t - 6*b <= -3*t
            # Quantum descriptor (at most s bits plus termination).
            assert 3+6*t-3*n <= -3*t
            # Hidden-key deletion, up to 5b bits of descriptors.
            assert 5*b+1+n+t-3*n <= -3*t
            # Correlation loss: m >= 2^(n/2-1) and 4s << m/8.
            assert t+2 < n//2-4 and t+1+n < 3*n-1
            seen += 1
        print("row bits", n, "last tested log budget", t-(left-8*b < n//2))
    assert seen >= 10000
    for ell in range(1, 321):
        j = 8*(ell+3)
        assert (2**(ell+2)+2)*3**j < 4**j
    print("budget tests", seen, "joint list prices", ell)


if __name__ == "__main__":
    addresses()
    deletion_case()
    prices()
