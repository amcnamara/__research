"""Exact controls for Pauli synthesis and the frozen-sector native update."""

from itertools import combinations, product
from math import comb


def mask(bits):
    return sum(1 << i for i in bits)


def parity(v):
    return v.bit_count() % 2


def binary_system(rows, n):
    pivots = {}
    for row, rhs in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row, rhs
                break
            other, bit = pivots[i]
            row, rhs = row ^ other, rhs ^ bit
        if not row and rhs:
            return None, None

    def complete(word, homogeneous):
        for i, (row, bit) in sorted(pivots.items()):
            if parity(row & word) != (0 if homogeneous else bit):
                word |= 1 << i
        return word

    free = [i for i in range(n) if i not in pivots]
    return complete(0, False), [complete(1 << i, True) for i in free]


def mod_four(rows, n):
    rows = [[x % 4 for x in row] for row in rows]
    odd = {}
    while True:
        pivot = next(((j, i) for j, row in enumerate(rows)
                      for i, v in enumerate(row[:-1]) if v % 2), None)
        if pivot is None:
            break
        j, i = pivot
        row = rows.pop(j)
        row = [x * row[i] % 4 for x in row]
        odd[i] = row
        for other in rows:
            coefficient = other[i]
            if coefficient:
                for k, x in enumerate(row):
                    other[k] = (other[k] - coefficient * x) % 4
    if any(row[-1] % 2 for row in rows):
        return None
    binary = [(mask(i for i, v in enumerate(row[:-1]) if v == 2), row[-1] // 2) for row in rows]
    solution, _ = binary_system(binary, n)
    if solution is None:
        return None
    values = [(solution >> i) & 1 for i in range(n)]
    for i, row in reversed(list(odd.items())):
        values[i] = (row[-1] - sum(x*y for x, y in zip(row[:-1], values)) + values[i]) % 4
    return values


def multiply(left, right):
    phase, x, z = left
    other, y, t = right
    return (phase + other + 2 * parity(z & y)) % 4, x ^ y, z ^ t


def synthesize(n, masks, rhs, commuting):
    _, basis = binary_system([(mask(s), 0) for s in masks], n)
    d = len(basis)
    u = [[j for j, v in enumerate(basis) if v >> i & 1] for i in range(n)]
    size = n + d*d

    def B(row, i, j):
        for a in u[i]:
            for b in u[j]:
                row[n + a*d + b] += 2

    rows = []
    for i in range(n):
        row = [0] * (size + 1)
        row[i] = 2
        B(row, i, i)
        rows.append(row)
    for i, j in commuting:
        row = [0] * (size + 1)
        B(row, i, j)
        B(row, j, i)
        rows.append(row)
    for s, bit in zip(masks, rhs):
        row = [0] * (size + 1)
        for i in s:
            row[i] = 1
        for i, j in combinations(s, 2):
            B(row, i, j)
        row[-1] = 2 * bit
        rows.append(row)
    values = mod_four(rows, size)
    if values is None:
        return None
    assert all(sum(x*y for x, y in zip(row[:-1], values)) % 4 == row[-1] % 4 for row in rows)
    paulis = [(values[i], mask(u[i]),
               mask(b for b in range(d) if sum(values[n + a*d + b] for a in u[i]) % 2))
              for i in range(n)]
    assert all(multiply(v, v) == (0, 0, 0) for v in paulis)
    assert all(multiply(paulis[i], paulis[j]) == multiply(paulis[j], paulis[i])
               for i, j in commuting)
    for s, bit in zip(masks, rhs):
        value = (0, 0, 0)
        for i in s:
            value = multiply(value, paulis[i])
        assert value == (2 * bit, 0, 0)
    return paulis


def context_pairs(scopes):
    return {tuple(sorted(p)) for s in scopes for p in combinations(s, 2)}


def algebra():
    rows = [tuple(range(i, i + 3)) for i in (0, 3, 6)] + [(i, i+3, i+6) for i in range(3)]
    fixed = context_pairs(rows)
    for rhs in product(range(2), repeat=6):
        assert synthesize(9, rows, rhs, fixed) is not None
        all_pairs = set(combinations(range(9), 2))
        flat = synthesize(9, rows, rhs, all_pairs)
        assert (flat is not None) == (sum(rhs) % 2 == 0)

    lines = sorted({tuple(sorted((x-1, y-1, (x^y)-1))) for x, y in combinations(range(1, 8), 2)})
    assert len(lines) == 7 and len(context_pairs(lines)) == 21
    count = 0
    for rhs in product(range(2), repeat=7):
        ordinary, _ = binary_system([(mask(s), b) for s, b in zip(lines, rhs)], 7)
        got = synthesize(7, lines, rhs, context_pairs(lines))
        assert (got is not None) == (ordinary is not None)
        count += got is not None
    assert synthesize(3, [(0, 1, 2)]*2, (0, 1), context_pairs([(0, 1, 2)])) is None
    assert synthesize(3, [(1,), (1,)], (1, 1), context_pairs([(0, 1, 2)])) is not None
    return count


def clause_chain(d, h):
    a, b, c, x, y, z = d
    j, k, l = h
    return sum((not (a or b or j), not (not j or c or k),
                not (not k or x or l), not (not l or y or z)))


def frozen_guard():
    square_scopes = [tuple(range(i, i+3)) for i in (0, 3, 6)] + [(i, i+3, i+6) for i in range(3)]
    square_rows = [(s, f) for j, s in enumerate(square_scopes)
                   for f in product(range(2), repeat=3) if sum(f) % 2 != (j == 5)]
    assert len(square_rows) == 24
    for d in product(range(2), repeat=6):
        prefix = [not any(d[:j]) for j in (2, 3, 4)]
        assert clause_chain(d, prefix) == min(clause_chain(d, h) for h in product(range(2), repeat=3))

    for old in product(range(2), repeat=3):
        losses = []
        for square in product(range(2), repeat=9):
            failures = 0
            for s, f in square_rows:
                row = old + tuple(square[i] != bit for i, bit in zip(s, f))
                h = tuple(not any(row[:j]) for j in (2, 3, 4))
                if any(old):
                    assert h == (not any(old[:2]), 0, 0)
                else:
                    assert h == (1, 1, not row[3])
                failures += clause_chain(row, h)
            losses.append(failures)
        assert min(losses) == (not any(old))
        if any(old):
            assert max(losses) == 0


def reset_controls():
    histogram = [0] * 5
    for blocks in product(range(8), repeat=4):
        deficit = sum(x == 0 for x in blocks)
        histogram[deficit] += 1
        repaired = [x if x else 1 for x in blocks]
        assert all(repaired) and sum(x != y for x, y in zip(blocks, repaired)) == deficit
    assert histogram == [comb(4, k) * 7**(4-k) for k in range(5)]
    return histogram


def cyclic_escape():
    n = 8
    scopes = [mask((i, (i + 1) % n, (i + 3) % n)) for i in range(n)]
    charges = [1, 0, 1, 1, 0, 1, 1, 0]
    target, basis = binary_system(list(zip(scopes, charges)), n)
    assert target is not None and not basis
    errors, resets = [0] * (n + 1), [0] * (n + 1)
    for old in range(1 << n):
        errors[sum(parity(old & s) != b for s, b in zip(scopes, charges))] += 1
        reset = target ^ old
        resets[reset.bit_count()] += 1
        assert all(parity((old ^ reset) & s) == b for s, b in zip(scopes, charges))
    assert errors == resets == [comb(n, i) for i in range(n + 1)]


if __name__ == "__main__":
    fano = algebra()
    frozen_guard()
    bins = reset_controls()
    cyclic_escape()
    print(f"64 square signs synthesized, exactly 32 with total commutation; "
          f"128 Fano signs agree with binary feasibility ({fano} accepted); "
          f"256 cyclic sectors and deterministic resets; 4096 old/square sectors; all 4096 four-pad reset costs {bins}")
