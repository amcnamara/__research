"""Distinct roles of an earlier label, an earlier word and a signed lookup."""
from collections import Counter
from itertools import product
from math import comb
from types import SimpleNamespace

from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, parity, public_rows, read_source, verify,
)


def fixture(p, eq, mask, sign):
    hist = p.history(len(eq), 4, list(eq)+[0]*(p.q-1-len(eq)), mask, sign)
    arms = public_rows(p, None, hist)
    blank = SimpleNamespace(**{k: getattr(p, k) for k in
                          ('mark', 'n', 'names', 'old', 'prefix', 'D',
                           'start', 'width_bits')}, source=())
    _, constraints, pins, probe = parse(blank, arms)
    assert constraints == tuple(eq) and pins == hist and probe == mask
    clauses = read_source(blank, arms[0])
    assert clauses == read_source(blank, arms[1]) == set(p.source)

    def check(word, bit):
        return verify(p, pins, bit, arms[bit], p.complete(pins, bit, [word]))

    return clauses, constraints, probe, pins[-1], check


def pair_certificate():
    # A proper universal source. Names 1..4 hold the two truth tables
    # of a pair of one-witness-bit predicates. 5 is the arm, 6 the proof.
    p = HashBody(6, [(1+2*y+w, -5 if y else 5, -6 if w else 6)
                     for y, w in product(range(2), repeat=2)])
    stats = Counter()
    for tables, sign in product(range(16), range(2)):
        rows = tuple((2 << j) + (tables >> j & 1) for j in range(4))
        _, eq, mask, z, check = fixture(p, rows, 32, sign)
        values = set()
        for y, w, bit in product(range(2), repeat=3):
            old = tables + 16*y + 32*w
            assert not any(parity(row & (2*old+1)) for row in eq)
            assert (parity(mask & (2*old+1)) ^ z) == y ^ sign
            is_true = (tables >> (2*y+w) & 1) and (y ^ sign) == bit
            assert check(old, bit) == is_true
            stats["verified", bool(is_true)] += 1
            if is_true:
                values.add(bit)
        stats[len(values)] += 1
    assert [stats[j] for j in range(3)] == [2, 12, 18]
    print("two trials", p.n, len(p.base), stats)


def equality(key):
    # Exactly one of the two-bit probes y has value 1. Exclude the
    # wrong table entry by one signed triple on y0, y1, hit.
    return HashBody(3, [(1-2*(y & 1), 2-4*(y >> 1), 3 if y == key else -3)
                        for y in range(4)])


def honest_key(clauses):
    return next((a < 0)+2*(b < 0) for a, b, c in clauses if c == 3)


def lookup():
    steps, pairs = Counter(), Counter()
    for key in range(4):
        p = equality(key)
        possible = []
        for equation, mask, sign in product(range(16), (2, 4, 8, 10, 14), range(2)):
            clauses, eq, m, z, check = fixture(p, (equation,), mask, sign)
            plain = honest_key(clauses)

            def answers(secret):
                labels = {}
                for y in range(4):
                    x = y+4*(y == secret)
                    if not parity(eq[0] & (2*x+1)):
                        labels[x] = parity(m & (2*x+1)) ^ z
                return labels

            live = answers(key)
            # Omitting the one hidden answer doesn't preserve every witness.
            shadow = answers(None)
            assert live == answers(plain)
            for w, bit in product(range(8), range(2)):
                good = check(w, bit)
                assert good == (live.get(w) == bit)
                steps["actual", good] += 1
            if len(set(live.values())) != 1:
                continue
            direct = next(iter(answers(plain).values()))
            steps["direct"] += 1
            if shadow:
                first = min(shadow)
                if check(first, shadow[first]):
                    assert shadow[first] == direct
                    phase = "accepted"
                else:
                    # Replay catches the guessed hidden key before any correction.
                    assert first == key
                    assert set(answers(first).values()) == {direct}
                    phase = "caught"
            else:
                # Every legal correction supplies the whole key in a hit.
                assert all(w == key+4 for w in live)
                phase = "request"
            steps[phase] += 1
            for w in live:
                possible.append((phase, direct, w, tuple(eq), m, z))

        for t, u in product(possible, repeat=2):
            # Two readers. They see the same first honest word even
            # when their two first predictions were different.
            phase1, label1, prior, _, _, _ = t
            phase2, label2, _, eq, m, z = u
            first = (0, 1) if phase1 == "request" else (label1,)*2
            if phase1 == "request":
                learned = prior & 3
                options = {parity(m & (1+2*x)) ^ z for y in range(4)
                           for x in [y+4*(y == learned)]
                           if not parity(eq[0] & (1+2*x))}
                assert options == {label2}
                second = (next(iter(options)),)*2
            else:
                second = (0, 1) if phase2 == "request" else (label2,)*2
            assert (label1, label2) in zip(first, second)
            pairs[phase1, phase2] += 1
    assert all(steps[k] > 0 for k in ("request", "caught", "accepted"))
    print("lookup", p.n, len(p.base), steps, "real word pairs", sum(pairs.values()))
    print("two requests before review", pairs["request", "request"])


def first_divergence():
    # Addresses 00 and 11, either with its proper key-indicator bit.
    # A reader answers 0 then 1. A correction supplies the 11 word.
    p = equality(3)
    for sign in range(2):
        for j, (rows, mask) in enumerate([((6,), 2), ((6, 2), 4)]):
            _, _, _, _, check = fixture(p, rows, mask, sign)
            accepted = {(w, bit ^ sign) for w, bit in product(range(8), range(2))
                        if check(w, bit)}
            assert accepted == ({(0, 0), (7, 1)} if j == 0 else {(0, 0)})
    print("earliest divergence flexible, later forced correction rejects 11")


def budgets():
    # d mistakes by an online predictor can be covered on J questions
    # by scheduling mistakes. Abstentions known before an answer need
    # only one guessed bit each, regardless of position.
    for d in range(1, 513):
        J = 4*d+8
        assert sum(comb(J, i) for i in range(d+1)) <= 2**(J-2)-1
    # d old answer errors or d hidden report bits. The latter are cut
    # into messages by weak compositions, and silence has no free clock.
    for b in (1, 8, 32, 128, 512):
        log_g, J = 2*b, 20*b
        patterns = sum(2**i * comb(J+i-1, i) for i in range(b+1))
        assert 2**(log_g+1)*patterns < comb(J, J//2)
    print("schedule inequalities", d, "last message budget", b)


if __name__ == "__main__":
    pair_certificate()
    first_divergence()
    lookup()
    budgets()
