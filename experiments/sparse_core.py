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


def layered_check():
    for layers in range(2, 6):
        size = 1 << (2 * layers)
        solutions = []
        for y in range(size):
            pairs = [(y >> (2 * i)) & 3 for i in range(layers)]
            odd = [value in (1, 2) for value in pairs]
            if odd[0] and all(not value or odd[(i + 1) % layers] for i, value in enumerate(pairs)):
                solutions.append(y)
        assert len(solutions) == 1 << layers
        for monomial in range(size):
            if monomial.bit_count() < layers:
                assert sum((y & monomial) == monomial for y in solutions) % 2 == 0
        # Use distinct tags p=2, q=3 within every layer. Their sum in F32 is 1.
        total = 0
        for y in solutions:
            weight = 1
            for i in range(2 * layers):
                tag = 2 + i % 2
                weight = times(weight, tag ^ (1 - (y >> i & 1)))
            total ^= weight
        assert total == 1
    print("cyclic deficiency-one counterfamilies and distinct-tag repair passed for 2..5 layers")


if __name__ == "__main__":
    main()
    layered_check()
