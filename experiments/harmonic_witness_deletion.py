"""Slowly delete affine buckets. Independently test the hybrid and signed requests."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, log
from random import Random

from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    public_rows,
    slot,
    verify,
)
from one_activation_body_for_all_hashes_and_parity_masks import (
    Alphabet,
    HashBody,
    parity,
)


def single(m):
    return int(m == 1)


def forced(m):
    return F(1, 2 ** (m - 1)) if m else 0


def charge(f, n):
    return sum(F(f(i), i) for i in range(1, n + 1))


def harmonic_reference():
    # An oblivious adversary on N tags, choosing a harmonic size then
    # a uniform subset. For a fixed nonempty output of size m check
    # the exact unnormalized frequencies for *each* positive overlap.
    entries = 0
    for n in range(1, 37):
        for m in range(1, n + 1):
            for i in range(1, m + 1):
                assert sum(
                    F(comb(m, i) * comb(n - m, k - i), k * comb(n, k))
                    for k in range(i, n + 1)
                ) == F(1, i)
                entries += 1
    print("harmonic reference", entries)


def rank(words):
    pivots = {}
    for v in words:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def tags(s):
    return [i for i in range(8) if s >> i & 1]


def buckets(q):
    # For a uniform binary affine map to log2(q) bits, all the words
    # in C are deleted iff every affine bit vanishes on their span.
    law = [F(1, q ** rank(2 * x + 1 for x in tags(s))) for s in range(256)]
    for b in range(8):
        for x in range(256):
            if not x >> b & 1:
                law[x] -= law[x | 1 << b]
    assert min(law) >= 0 and sum(law) == 1
    if q <= 8:
        raw = Counter(
            sum(
                1 << x
                for x in range(8)
                if not any(parity((2 * x + 1) & a) for a in rows)
            )
            for rows in product(range(16), repeat=q.bit_length() - 1)
        )
        assert all(raw[x] == sum(raw.values()) * law[x] for x in range(256))
    return [(mask, p) for mask, p in enumerate(law) if p]


def occupation():
    # Infinite visits before absorption divided by q.
    labels = [Alphabet(3).tag(x, 4) for x in range(8)]
    assert rank(labels) == 8
    for q in (2, 4, 8, 32, 256, 4096):
        law = buckets(q)
        values = {single: [F(0)], forced: [F(0)]}
        for t in range(1, 256):
            m = t.bit_count()
            nxt = Counter()
            for mask, p in law:
                nxt[t & ~mask] += p
            assert sum(p * (m - y.bit_count()) for y, p in nxt.items()) == F(m, q)
            assert forced(m) == F(2, 2 ** rank(labels[i] for i in tags(t)))
            leave = 1 - nxt.pop(t, F(0))
            for f, v in values.items():
                a = F(f(m), q) + sum(p * v[y] for y, p in nxt.items())
                v.append(a / leave)
                assert v[-1] <= charge(f, m)
        s, g = values[single], values[forced]
        print(
            "buckets",
            q,
            "min single",
            float(min(s[1:])),
            "min forced",
            float(min(g[1:])),
            "min forced + identity",
            float(min(g[i] + forced(i.bit_count()) for i in range(1, 256))),
            "full forced",
            float(g[-1]),
        )
    assert min(s[1:]) > F(999, 1000)
    assert g[1] == 1 and 0 < charge(forced, 8) - g[-1] < F(1, 4096)
    print("forced charge on eight", charge(forced, 8), "limit", 2 * log(2))


def example():
    # Two tag bits, three blocks with four unique-source slots each.
    # A slot on one bit accepts a prescribed value, or nothing.
    matrices = [(1, 2), (0, 1), (3, 3)]

    def index(i, t):
        a, b = matrices[i]
        return 4 * i + parity(t & a) + 2 * parity(t & b)

    rng = Random(1804)
    all_yes = tuple(rng.randrange(2) for _ in range(12))

    def accepts(x, slots):
        # Evaluate the entire circuit including the zero padding.
        for i in range(3):
            j = index(i, x & 3)
            block = (x >> (2 + 4 * i)) & 15
            if slots[j] is None or block != (slots[j] << (j - 4 * i)):
                return False
        return True

    def graph(t, slots):
        # No access to an unavailable word even at an intermediate step.
        return t + sum(slots[index(i, t)] << (2 + index(i, t)) for i in range(3))

    full = {x for x in range(1 << 14) if accepts(x, all_yes)}
    assert rank(2 * x + 1 for x in full) == 4  # Not affine.
    n = empty = trial = 0
    regional = [F(0) for _ in range(4)]
    for h in range(4):
        for rhs in product(range(4), repeat=h):
            excluded = [4 * i + b for i, b in enumerate(rhs)]
            known = {j: x for j, x in enumerate(all_yes) if j not in excluded}
            r = {
                graph(t, known)
                for t in range(4)
                if all(index(i, t) != j for i, j in enumerate(excluded))
            }
            n += 1
            empty += not r
            for step in range(4):
                slots = tuple(
                    None if i in excluded[:step] else v for i, v in enumerate(all_yes)
                )
                actual = {x for x in range(1 << 14) if accepts(x, slots)}
                assert r <= actual and (step < h or r == actual)
                # A toy observer inspecting slot descriptions, retaining
                # all words until two replacements have happened.
                kept = actual if slots.count(None) < 2 else set(sorted(actual)[:1])
                regional[step] += F(single(len(r & kept)), 4 ** (h + 1))
                trial += 1
    assert regional[0] == regional[1] < regional[-1]
    print("regions, empty, hybrid trials", n, empty, trial, "scores", *regional)


class SlowBody(HashBody):
    """Use paired affine equations in the old history, disabling old unary gates."""

    def __init__(self):
        # Source accepts exactly 1, 2 and 4.
        super().__init__(
            3,
            [
                tuple((i + 1) * (-1) ** (x >> i & 1) for i in range(3))
                for x in range(8)
                if x.bit_count() != 1
            ],
        )
        w = self.width_bits
        u = tuple(range(1, w + 1))
        for i in range(3):
            hits = []
            for j in (2 * i, 2 * i + 1):
                a = 1 + 2 * w + j * 4
                val = a
                for l, v in enumerate(self.old):
                    val = self.xor(val, self.land(a + 1 + l, v))
                hits.append(val)
            self.require(-self.lt(self.constant(i, w), u), *hits)
        active = set()
        for row in self.requirements:
            row = set(row)
            if not any(-a in row for a in row):
                active.update(ternary(tuple(row), self.n))
        self.base = frozenset(active)
        assert len({slot(self.n, c) for c in active}) == len(active)


def signed():
    p = SlowBody()
    checked = 0
    rows = [2, 4, 4, 8, 8, 2, 0]
    tallies = []
    for h in range(4):
        counts = [0] * 4
        for z, m in product(range(2), range(8)):
            hist = p.history(h, 0, rows, 2 * m, z)
            trials = public_rows(p, None, hist)
            allowed = set()
            for x, b in product(range(8), range(2)):
                valid = verify(p, hist, b, trials[b], p.complete(hist, b, [x]))
                old = x in ((1, 2, 4), (1, 2), (2,), ())[h]
                assert valid == (old and b == z ^ parity(m & x))
                if valid:
                    allowed.add(b)
                checked += 1
            counts[sum(1 << b for b in allowed)] += 1
        tallies.append(counts)
        assert counts[1] == counts[2] == 8 * forced(3 - h)
    print("public", p.n, len(p.base), checked, "dead,0,1,both", tallies)


if __name__ == "__main__":
    harmonic_reference()
    occupation()
    example()
    signed()
