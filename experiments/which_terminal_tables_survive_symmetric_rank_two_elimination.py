"""Exhaustive reconstruction of binary terminal signatures from radius two."""
from itertools import combinations, product

from isolated_words_from_private_linear_fibers import basis, invertible


def value(k, rows, x):
    return invertible([(1 << i) ^ (r if x >> i & 1 else 0) for i, r in enumerate(rows)])


def table(k, rows, origin):
    return sum(value(k, rows, origin ^ x) << x for x in range(1 << k))


def reconstructed(k, data, w):
    def f(s):
        return data >> (w ^ s) & 1
    assert f(0)
    diagonal = [f(1 << i) ^ 1 for i in range(k)]
    rows = [v << i for i, v in enumerate(diagonal)]
    for i, j in combinations(range(k), 2):
        a, b = 1 << i, 1 << j
        c = f(a | b) ^ f(a) ^ f(b) ^ 1
        entry = c ^ (diagonal[i] & diagonal[j])
        rows[i] |= entry << j
        rows[j] |= entry << i
    return rows, table(k, rows, w)


def realizable(k):
    results = {0}
    pairs = [(i, j) for i in range(k) for j in range(i, k)]
    for entries in product(range(2), repeat=len(pairs)):
        rows = [0] * k
        for a, (i, j) in zip(entries, pairs):
            rows[i] |= a << j
            rows[j] |= a << i
        for w in range(1 << k):
            results.add(table(k, rows, w))
    return results


def greedy_terminal(rows, vectors):
    current = rows[:]
    word = 0
    while len(basis(current)) < len(current):
        rank = len(basis(current))
        choice = next((i for i, v in enumerate(vectors) if len(basis(current + [v])) > rank), None)
        if choice is None:
            return None
        u = vectors[choice]
        current = [r ^ (u if u >> j & 1 else 0) for j, r in enumerate(current)]
        word ^= 1 << choice
        assert len(basis(current)) == rank + 1
    return word


def greedy_controls():
    k = 3
    pairs = [(i, j) for i in range(k) for j in range(i, k)]
    cases = 0
    for values in product((0, 1), repeat=len(pairs)):
        base = [0] * k
        for a, (i, j) in zip(values, pairs):
            base[i] |= a << j
            base[j] |= a << i
        for vectors in product(range(1 << k), repeat=2):
            good = []
            for x in range(4):
                rows = base[:]
                for i, v in enumerate(vectors):
                    if x >> i & 1:
                        rows = [r ^ (v if v >> j & 1 else 0) for j, r in enumerate(rows)]
                if invertible(rows):
                    good.append(x)
            got = greedy_terminal(base, vectors)
            assert got in good if good else got is None
            cases += 1
    return cases


def main():
    counts = []
    origins = 0
    for k in range(1, 4):
        actual = realizable(k)
        for data in range(1 << (1 << k)):
            for w in range(1 << k):
                if data >> w & 1:
                    _, generated = reconstructed(k, data, w)
                    assert (generated == data) == (data in actual)
                    origins += 1
        counts.append(len(actual))
        if k < 3:
            assert len(actual) == 1 << (1 << k)
    for data in actual:
        for w, y in product(range(8), repeat=2):
            if w == y or not (data >> w & data >> y & 1):
                continue
            difference = w ^ y
            for i in range(3):
                if difference >> i & 1:
                    assert any(move >> i & 1 and not move & ~difference and move.bit_count() <= 2
                               and data >> (w ^ move) & 1 for move in range(1, 8))
    eq = 1 | (1 << 7)
    for target in (eq, 255 ^ eq):
        for shift in range(8):
            signed = sum((target >> (x ^ shift) & 1) << x for x in range(8))
            assert signed not in actual
            for w in range(8):
                if signed >> w & 1:
                    rows, recovered = reconstructed(3, signed, w)
                    assert recovered ^ signed == 1 << (7 ^ w)
                    assert recovered in actual
                    # Concrete 2k-coordinate inverse block [[0,I],[I,K]].
                    big = [1 << (3+i) for i in range(3)]
                    big.extend((1 << i) | (r << 3) for i, r in enumerate(rows))
                    for x in range(8):
                        bit = invertible([r ^ ((1 << i) if i < 3 and (x ^ w) >> i & 1 else 0)
                                          for i, r in enumerate(big)])
                        assert bit == recovered >> x & 1
    print(f"Representable terminal tables at arities 1, 2, 3: {counts}.")
    print(f"{greedy_controls()} deterministic support searches and every feasible ternary exchange verified.")
    print(f"{origins} passing origins checked; every signed NAE and equality one-point repair verified.")


if __name__ == '__main__':
    main()
