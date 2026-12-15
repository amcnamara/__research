"""Finite minimax checks. Delete sources only after constructing the graph."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, sqrt
from random import Random

from harmonic_witness_deletion import forced, single
from lookup_on_one_shared_register_per_block import assignments, circuit


def pair(d):
    # Pin coordinates in which two tags agree. Tie all the others to one pivot.
    universe = range(2**d)
    forms = [1 << i for i in range(d)]
    forms += [x | y for x, y in combinations(forms, 2)]
    max_pins = 0
    total = 0
    for a, b in combinations(universe, 2):
        facts = [
            (e, (a & e).bit_count() % 2)
            for e in forms
            if not ((a ^ b) & e).bit_count() % 2
        ]
        # One equation for each fixed coordinate, then one for each other difference.
        pivot = (a ^ b) & -(a ^ b)
        short = [(e, t) for e, t in facts if e.bit_count() == 1 or e & pivot]
        assert len(short) == d - 1
        rest = {
            z for z in universe if all((z & e).bit_count() % 2 == t for e, t in short)
        }
        assert rest == {a, b}
        max_pins = max(max_pins, len(short))
        total += 1
    print("all address pairs", d, total, "bank", len(forms), "pins", max_pins)


def planted_pairs():
    # One block of four addresses selects one of four two-bit sources.
    pairs = 0
    for a, b in combinations(range(4), 2):
        off = 15 - (1 << a) - (1 << b)
        rows = circuit(off)[:12]
        xs = {x for x in assignments(rows) if not x & 0b11001100}
        assert len(xs) == 2 and {x & 3 for x in xs} == {a, b}
        pairs += 1
    print("two-bit source pairs", pairs)
    for n in (4, 8, 16, 32, 64, 128):
        cut = max(F(t * (n - t), comb(n, 2)) for t in range(n + 1))
        assert cut == F(1, 2) + F(1, 2 * n - 2)
        print("balanced cut", n, cut)


def finite_game():
    tvcases = 0
    for n in range(2, 39):
        for h in range(1, n):
            p = F(h, n)
            for k in range(1, n):
                diff = (
                    sum(
                        abs(
                            F(comb(h, j) * comb(n - h, k - j), comb(n, k))
                            - comb(k, j) * p**j * (1 - p) ** (k - j)
                        )
                        for j in range(k + 1)
                    )
                    / 2
                )
                assert diff <= F(k, n - k)
                tvcases += 1
    print("hypergeometric gaps", tvcases)

    def hit(k, p, f):
        return sum(
            f(j) * comb(k, j) * p**j * (1 - p) ** (k - j) for j in range(1, k + 1)
        )

    for f, x in ((forced, F(4, 7)), (single, 1 - 1 / sqrt(3))):
        derivative = (
            3 - 9 * x + F(21, 4) * x * x if f == forced else 3 - 12 * x + 9 * x * x
        )
        w = -derivative / (1 - derivative)
        scores = [hit(i, x, f) for i in range(1, 4)]
        assert abs(min(scores) - x) < 1e-14
        assert w + (1 - w) * f(3) < x
        for i in range(1025):
            p = F(i, 1024)
            assert float(p * w + (1 - w) * hit(3, p, f)) <= float(x) + 1e-14
        print("one through three", f.__name__, x, w, scores)


def trial(d, maps, k, attempts):
    # Collision prefilters are chosen independently of the desired size-k set.
    pool = range(1 << d)
    rng = Random(1819 + d + maps * k)
    q = 1 << (2 * k - 1).bit_length()
    missed = 0
    for _ in range(attempts):

        def values():
            cols = [rng.randrange(q) for _ in range(d)]
            val = [0]
            for c in cols:
                val += [a ^ c for a in val]
            return val

        codes = [values() for _ in range(maps)]
        want = set(rng.sample(pool, k))
        known = [{table[x] for x in want} for table in codes]
        got = {
            x
            for x in pool
            if all(t[x] in hits for t, hits in zip(codes, known, strict=True))
        }
        assert want <= got
        missed += want != got
    return missed


if __name__ == "__main__":
    for d in range(1, 8):
        pair(d)
    planted_pairs()
    finite_game()
    for k in (3, 9, 16):
        sparse = trial(9, 3, k, 128)
        padded = trial(9, 21, k, 128)
        print("bank size", k, "errors over 128", sparse, padded)
        assert sparse and not padded
