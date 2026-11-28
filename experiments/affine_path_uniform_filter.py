"""Check uniform affine-seed losses on the guarded cyclic ternary frontend."""

from collections import Counter
from fractions import Fraction
from itertools import product

from reading_one_affine_path_syndrome import evidence, loss, syndrome_word


def cycle_clauses(size, signed=False):
    return [tuple((1 + (i + j) % size) * (-1 if signed and (i + 2*j) % 3 == 0 else 1)
                  for j in range(3)) for i in range(size)]


def guarded(clauses, size, copies):
    switch = size + 1
    result = [(switch, switch, switch)] * copies
    for i, (a, b, c) in enumerate(clauses):
        helper = switch + i + 1
        result.extend([(-switch, a, helper), (-helper, b, c)])
    return result


def cyclic_histogram(clauses, switch, copies):
    # Trace the last two old bits around the cycle. Each transition sums
    # over both private helpers, keeping the exact native-loss histogram.
    totals = Counter()
    for start in product(range(2), repeat=2):
        states = {(start, copies * (1 - switch)): 1}
        for row in clauses:
            following = Counter()
            for ((a, b), previous), count in states.items():
                for c in range(2):
                    u, v, w = [bit ^ (lit < 0) for bit, lit in zip((a, b, c), row)]
                    following[((b, c), previous + int(switch and not u))] += count
                    following[((b, c), previous + int(not (v or w)))] += count
            states = following
        for (end, score), count in states.items():
            if end == start:
                totals[score] += count
    return totals


def direct_controls():
    observations = 0
    for n in (3, 4, 5):
        for signed in (False, True):
            rows = cycle_clauses(n, signed)
            native = guarded(rows, n, 1)
            checks = evidence(native)
            histograms = [Counter(), Counter()]
            for word in range(1 << (2*n + 1)):
                syndrome = syndrome_word(native, word)
                assert all((syndrome & mask).bit_count() % 2 == rhs for mask, rhs in checks)
                score = loss(native, word)
                assert syndrome.bit_count() == 3*len(native) + 4*score
                histograms[(word >> n) & 1][score] += 1
                observations += 1
            for switch, counts in enumerate(histograms):
                assert counts == cyclic_histogram(rows, switch, 1)
                mean = Fraction(sum(score * k for score, k in counts.items()), sum(counts.values()))
                assert mean == (Fraction(3*n, 8) if switch else 1 + Fraction(n, 8))
    return observations


def main():
    print(f"Checked {direct_controls()} literal encodings, guarded losses and cyclic transfers.")
    for m in (32, 64, 128, 256):
        rows = cycle_clauses(m)
        totals = sum((cyclic_histogram(rows, y, m//32) for y in (0, 1)), Counter())
        assert sum(totals.values()) == 2**(2*m + 1)
        mass = Fraction(sum(count for score, count in totals.items() if score <= m//16),
                        sum(totals.values()))
        # Substitute the reference with 2^m old words and the worst legal odds.
        k = 7*(2*m + m//32)
        assert Fraction(k, 200) + 1 + m - 89*(m//8) < -10*m
        print(f"m={m:3} uniform low-loss probability {float(mass):.10g}")


if __name__ == "__main__":
    main()
