"""Deterministic contraction probes on all pairs of two-bit matched alternatives."""
from itertools import product


def times(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a = (a << 1) ^ (0b100101 if a & 16 else 0)
        b >>= 1
    return value


def power(a, n):
    value = 1
    while n:
        if n & 1:
            value = times(value, a)
        a = times(a, a)
        n >>= 1
    return value


def clause_bit(form, y):
    normal, offset = form
    return ((normal & y).bit_count() % 2) ^ offset


def main():
    tested = 0
    conditions = list(product(range(4), range(2)))
    for alt0, alt1, extra in product(conditions, repeat=3):
        clauses = [((1, 1), alt0), ((2, 1), alt1), (extra,)]
        solutions = [y for y in range(4) if all(any(clause_bit(lit, y) for lit in row) for row in clauses)]
        detected = False
        for a in range(32):
            values = []
            for y in range(4):
                weight = 1
                for row in clauses:
                    tagged = 0
                    for i, literal in enumerate(row):
                        if clause_bit(literal, y):
                            tagged ^= power(a, i)
                    weight = times(weight, tagged)
                hash_value = (y & 1) ^ (a if y & 2 else 0)
                assert times(hash_value, hash_value) == ((y & 1) ^ (times(a, a) if y & 2 else 0))
                values.append((hash_value, weight))
            for exponent in range(max(1, len(solutions))):
                moment = 0
                for hashed, weight in values:
                    moment ^= times(weight, power(hashed, exponent))
                if moment:
                    detected = True
                    break
            if detected:
                break
        assert detected == bool(solutions)
        tested += 1
    print(f"{tested} small affine cores passed deterministic tagged-moment detection")


if __name__ == "__main__":
    main()
