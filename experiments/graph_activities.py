"""Check the signed expansion and the terminal activity threshold exactly."""
from fractions import Fraction
from itertools import combinations


def main():
    n = 4
    pairs = list(combinations(range(n), 2))
    cube = range(1 << n)
    tests = 0
    for code in range(1 << len(pairs)):
        rows = [0] * n
        for i, (u, v) in enumerate(pairs):
            if code >> i & 1:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
        odd = [sum(((row & mask).bit_count() % 2) << j for j, row in enumerate(rows)) for mask in cube]
        for activity in (1, 2, 3):
            coefficients = []
            # Numerators after scaling all coefficients by 2^n.
            for t in cube:
                numerator = activity ** t.bit_count()
                for j in range(n):
                    if not (t >> j & 1):
                        numerator *= 2 + (-activity if odd[t] >> j & 1 else activity)
                coefficients.append(numerator)
            for marks in cube:
                actual = sum(activity ** s.bit_count() for s in cube if not (s & (odd[s] ^ marks)))
                transformed = sum((-1 if (t & marks).bit_count() % 2 else 1) * a
                                  for t, a in enumerate(coefficients))
                assert transformed == (1 << n) * actual
                tests += 1
            if activity <= 2:
                assert min(coefficients) >= 0
    for activity in (Fraction(1, 2), 1, 2, Fraction(201, 100), 3):
        assert (1 + activity * activity > 1 + 2 * activity) == (activity > 2)
    print(f"{tests} exact partition transforms and the triangle threshold passed")


if __name__ == "__main__":
    main()
