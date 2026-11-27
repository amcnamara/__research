"""Finite controls for affine literal coordinates, erasures, and reset collapse."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from prescribed_clause_exceptions import distribution, local_weights


def echelon(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return basis


def reduce_form(row, basis):
    for pivot in sorted(basis, reverse=True):
        if row >> pivot & 1:
            row ^= basis[pivot]
    return row


def control(blocks, sites, omit=()):
    literal_rows = [sum(1 << (2*i + (sign >> pos & 1)) for pos, i in enumerate(scope))
                    for scope, sign in blocks]
    basis = echelon(row for idx, row in enumerate(literal_rows) if idx not in omit)
    differences = [reduce_form(3 << (2*i), basis) for i in range(sites)]
    free = [j for j in range(2*sites) if j not in basis]
    counts = [0] * len(blocks)
    total_bias = 0
    for bits in range(1 << len(free)):
        seed = sum((bits >> j & 1) << p for j, p in enumerate(free))
        lit = sum(((reduce_form(1 << j, basis) & seed).bit_count() % 2) << j
                  for j in range(2*sites))
        flags = [bool((d & seed).bit_count() % 2) for d in differences]
        fixed = sum((1 ^ (lit >> (2*j) & 1)) << j for j in range(sites) if flags[j])
        words = [w for w in range(1 << sites)
                 if all(not flags[j] or (w ^ fixed) >> j & 1 == 0 for j in range(sites))]
        actual = sum(sum(1 if wt % 2 else -1 for wt in local_weights(blocks, w))
                     for w in words)
        predicted = 0
        for idx, (scope, _) in enumerate(blocks):
            if all(flags[j] for j in scope):
                counts[idx] += 1
                predicted += (-1)**((literal_rows[idx] & lit).bit_count() % 2)
        assert actual == predicted * len(words)
        total_bias += predicted
    for (scope, _), count in zip(blocks, counts):
        d = [differences[j] for j in scope]
        feasible = all(d) and bool(d[0] ^ d[1] ^ d[2])
        exact = Fraction(1, 2**len(echelon(d))) if feasible else 0
        assert Fraction(count, 2**len(free)) == exact
    return total_bias, 1 << len(free)


def edge_collapse():
    # Three singleton fibres. Keep proper rows only and collect the exact two-row proofs.
    width = 3
    full = (1 << width) - 1
    rows = set()
    pairs = []
    for x, y in product(range(full + 1), repeat=2):
        z = full ^ x ^ y
        for reset in range(full + 1):
            a, b = (y & ~reset) | (x & reset), (z & ~reset) | (x & reset)
            if a ^ b not in (0, full):
                rows.add((x, a, b))
    for j in range(width):
        for z in range(full + 1):
            if z >> j & 1 == 0:  # spin +1 is represented by zero
                continue
            x = 1 << ((j + 1) % width)
            y = full ^ x ^ z
            assert (x, y, z) in rows and (x, y, z ^ (1 << j)) in rows
            pairs.append((z, z ^ (1 << j)))
    matrix = echelon((1 << x) ^ (1 << (8+y)) ^ (1 << (8+z)) for x, y, z in rows)
    assert all(not reduce_form((1 << (8+a)) ^ (1 << (8+b)), matrix) for a,b in pairs)
    return len(rows), len(pairs)


def main():
    rng = Random(143)
    checks = 0
    scopes = list(combinations(range(4), 3))
    for _ in range(24):
        blocks = [(rng.choice(scopes), rng.randrange(8)) for _ in range(9)]
        for omit in ((), (0, 1, 2)):
            control(blocks, 4, omit)
            checks += 1
    # All five allowed translations of one scope isolate a unique raw word.
    blocks = [((0, 1, 2), s) for s in range(8) if s.bit_count() != 2]
    assert [w for w in range(8) if 2 not in local_weights(blocks, w)] == [0]
    assert control(blocks, 3)[0] == 0
    assert distribution()
    rows, edges = edge_collapse()
    print(f"{checks} signed and punctured systems, isolated witness with zero separation, "
          f"{rows} proper query triples and {edges} single-reset cube equalities passed.")


if __name__ == "__main__":
    main()
