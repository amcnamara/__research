"""Finite controls for the prescribed exponential rate on binary inputs.

A label is the leading bit of its row's unique private key. Counts use
exact rationals. No random experiment models a full oracle separation.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, isqrt


def exponent_width(c, bits):
    """R(l) = l + 2^exponent_width(C,l)."""
    return ceil(c * bits) + 1 + isqrt(bits - 1)


def accounting():
    schedules = lower = exposures = 0
    too_short = []
    for c in (F(1, 4), F(2, 3), F(1), F(7, 4), F(5)):
        d = ceil(c) + 3
        a = 1 + 1 // c
        assert a * c > 1 and d > c + 1
        previous = 0
        for z in range(1, 129):
            length = z + (1 << exponent_width(c, z))
            assert length > previous and length > 1 << (z // a)
            previous = length
            schedules += 1
        for n in (64, 256, 1024, 4096):
            s = ceil(c * n) + 5  # explicitly allow a multiplicative constant
            visible = sum(1 << z for z in range(1, n+1)
                          if z + (1 << exponent_width(c, z)) <= 1 << s)
            assert exponent_width(c, n) > s
            m = 1 << n
            if 16 * visible >= m:
                too_short.append((c, n))
                continue
            # Quarter-ball term <= 2^(-m/8), by raising to the eighth.
            assert F(2**8, 3**6) < F(1, 2)
            # The last transcript factor is < 2 via the geometric sum.
            assert n + s + 1 - d*n <= -2
            lower += 1
        for r in (64, 65, 76, 256, 1024):
            n = 16 * r.bit_length() + 1
            # One factor for descriptions, the rest from the sampling tree.
            assert F(4 * r**6, 1 << (d*n)) < F(1, r**10)
            # Squared additive probability error upper bound after hybrid.
            assert F(16 * r**2 * r, r**6) < F(1, 6**2)
            exposures += 1
    assert too_short == [(1,64), (F(7,4),64), (5,64), (5,256)]
    print("short lengths excluded by information budget", too_short)
    print("address budgets", schedules, "aggregate charges", lower,
          "hybrid checks", exposures)


ROWS, KEYS = 4, 16
TABLES = KEYS**ROWS
HALF = KEYS // 2


def marked(g, address):
    return g[address // KEYS] == address % KEYS


def step(weights, known):
    """Reference query distributions, with total mass possibly below one."""
    if weights == "light":
        return {KEYS * i: F(1, ROWS) for i in range(ROWS)}
    if weights == "coherent":
        # H, phase on row 0 key {0,1}, H. At the second query the branch
        # selects the key 0 of row 1 or row 2. Average the two queries.
        signs = [1 - 2 * int(x in known) for x in (0, 1)]
        c, s = F(sum(signs), 2), F(signs[0] - signs[1], 2)
        assert c*c + s*s == 1
        return {0: F(1, 4), 1: F(1, 4), KEYS: c*c/2, 2*KEYS: s*s/2}
    if weights == "stall":
        # The reference changes its mind after inserting 0.
        if not known:
            return {0: F(1)}
        return {i*KEYS: F(1, 4) for i in range(1, 4)}
    raise ValueError(weights)


def run_bad(g, rule, r, tau):
    """Existence of any bad run, allowing every heavy tie."""
    @cache
    def visit(d):
        if len(d) == r:
            return "heavy"
        p = step(rule, d)
        unseen = [x for x in p if x not in d and marked(g, x)]
        if (all(p[x] <= tau for x in unseen)
                and sum(p[x] for x in unseen) >= (r-len(d))*tau):
            return "late light" if d else "early light"
        for x in unseen:
            if p[x] >= tau and (bad := visit(d | {x})):
                return bad
        return None

    return visit(frozenset())


def leaves(rule, r):
    """Construct all weighted guesses first, with no table argument."""
    out = Counter()

    def visit(d, s, mass):
        if len(s) == r:
            out[s] += mass
            return
        for x, w in step(rule, d).items():
            if x in s or not w:
                continue
            visit(d | {x}, s | {x}, mass * w/2)
            visit(d, s | {x}, mass * w/2)

    visit(frozenset(), frozenset(), F(1))
    assert sum(out.values()) <= 1 and all(len(s) == r for s in out)
    return out


def weight_checks():
    checks = 0
    for name, r, tau in (("light", 2, F(3, 10)),
                         ("coherent", 2, F(1, 4)),
                         ("stall", 2, F(1, 3))):
        out = leaves(name, r)
        expected = sum(mass * F(1, KEYS**r) for s, mass in out.items()
                       if len({x // KEYS for x in s}) == r)
        gain = F(0)
        bad = Counter()
        for g in product(range(KEYS), repeat=ROWS):
            w = sum(mass for s, mass in out.items()
                    if all(marked(g, x) for x in s))
            gain += w
            result = run_bad(g, name, r, tau)
            if result:
                bad[result] += 1
                assert w >= (tau/2)**r
            checks += 1
        assert gain == TABLES * expected
        assert 0 < sum(bad.values()) * (tau/2)**r <= gain <= F(TABLES, KEYS**r)
        if name == "light":
            assert bad["early light"] > 0
        elif name == "coherent":
            assert bad["heavy"] > 0
        else:
            assert bad["late light"] > 0
        print("weights", name, dict(bad), "mean", expected, "leaf sets", len(out))
    print("weighted table trials", checks)

def decode(adv, g=None, slots=None):
    """Replay all runs using just one common advice bit and first-hit slots."""
    known = set()
    first = []
    repeated = 0
    slot = 0

    def ask(x):
        nonlocal slot, repeated
        earlier = x in known
        if g is None:
            answer = earlier or slot in slots
        else:
            answer = marked(g, x)
        if answer:
            if earlier:
                repeated += 1
            else:
                known.add(x)
                first.append(slot)
        slot += 1
        return int(answer)

    guess = []
    for i in range(ROWS):
        a = ask(0)
        b = ask(0 if a else i*KEYS + ((5*i+adv+1) % KEYS))
        guess.append((adv + i + a + b) % 2)
    assert slot == 2 * ROWS
    return tuple(guess), tuple(first), repeated


def first_hit_counts():
    q = 2 * ROWS
    groups = Counter()
    joint = Counter()
    fixed = Counter()
    repeated = 0
    # Even give the pattern chooser all hidden keys.
    for g in product(range(KEYS), repeat=ROWS):
        labels = tuple(int(z >= HALF) for z in g)
        scores = []
        for adv in (0, 1):
            guesses, signature, repeats = decode(adv, g)
            assert decode(adv, slots=signature) == (guesses, signature, repeats)
            repeated += repeats
            errors = sum(b != p for b, p in zip(labels, guesses))
            groups[adv, signature, errors] += 1
            scores.append(errors)
            fixed[adv, errors] += 1
        joint[min(scores)] += 1
    mass = Counter()
    for (adv, signature, errors), amount in groups.items():
        j = len(signature)
        assert len(set(signature)) == j <= ROWS
        assert amount <= comb(ROWS, errors) * HALF**(ROWS-j)
        mass[adv, j, errors] += amount
    for (adv, j, errors), amount in mass.items():
        assert amount <= comb(q, j) * comb(ROWS, errors) * HALF**(ROWS-j)
    assert joint[0] > max(fixed[0, 0], fixed[1, 0])
    bound = F(2, 2**ROWS) * (1 + F(1, HALF))**q
    assert F(joint[0], TABLES) <= bound < 1
    assert repeated > 0
    print("common advice", fixed[0, 0], fixed[1, 0], "adaptive best", joint[0],
          "of", TABLES, "repeated hits", repeated, "best error counts", sorted(joint.items()))


if __name__ == "__main__":
    accounting()
    first_hit_counts()
    weight_checks()
