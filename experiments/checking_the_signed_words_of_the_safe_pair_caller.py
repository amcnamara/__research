"""Test the emitted Lean words on the independent signed printer.

Input is the output of lean --run lean/SafeFindRoundtrip.lean.
The large arithmetic files are checked before expansion, with exact
physical indices. No attempt is made to store a 100-billion-bit word.
"""

from itertools import combinations, product
from math import isqrt
from sys import stdin

from checking_matching_requests_without_the_construction_labels import shuffle
from keeping_one_unseen_release_in_the_ternary_strip import Paired
from programming_a_single_ternary_strip_by_matching_requests import (
    design, fixture, literal, pad, prescribe,
)
from recovering_the_clause_matrix_of_a_single_ternary_strip import probe
from releasing_one_vertex_of_a_programmed_matching import Model, valid


def get(kind):
    token, *data = next(stdin).split()
    assert token == kind
    return data


def digits(n, t):
    return [(t >> j) & 1 for j in range(n)]


def ban(first, second, i, j, n):
    if first == second:
        return i, j, first + second
    return j, n + i, second + 1 - first


def raw(n):
    size = 2 * n
    signs = [1] * n + [-1] * n
    rows = [{j, j + n} for j in range(n)] * 2
    layout = design(size, signs)
    k, sites, order, Q, shifts, gates = layout
    prescribed = prescribe(gates, Q, signs, rows)
    sheets = []
    for t in range(1 << n):
        m, i, w = get("raw")
        assert (int(m), int(i)) == (n, t)
        bits = bytearray(int(x) for x in w)
        assert len(bits) == 54 * len(sites) + 2 * len(prescribed)
        sheets.append(bits)

    # Each column in the proof contains two sites, in turn. The printer
    # places the long and short edges of ALL sites before the inner ones.
    edges = []
    for lower in order:
        for v in (lower, (lower + k) % len(sites)):
            edges.extend([2 * v, 2 * v + 1])
            edges.extend(2 * len(sites) + 4 * v + i for i in range(4))
    assert sorted(edges) == list(range(6 * len(sites)))

    for seed in (37, 38):
        plain, renaming = fixture(len(sites), k, shifts, Q[0], Q[2], seed)
        pins = [literal(renaming, e, t) for e, t in prescribed.items()]
        body, signed = shuffle(pad(plain, pins), seed + 22)
        serialization = [renaming[9 * e + j] for e in edges for j in range(1, 10)]
        serialization.extend(range(len(renaming) + 1, len(sheets[0]) + 1))
        serialization = list(map(signed, serialization))
        assert len(set(map(abs, serialization))) == len(sheets[0])
        names = {}
        for i, j in combinations(range(n), 2):
            for u, v in product(range(2), repeat=2):
                row, col, z = ban(u, v, i, j, n)
                actual = signed(renaming[9 * probe(layout, row, col) + 1 + 3 * ((-z) % 3)])
                names[i, j, u, v] = actual
                assert serialization[address(k, row, col, z)] == actual
        assert len(set(map(abs, names.values()))) == len(names)

        history = [-names[i, j, 1, 1] for i, j in combinations(range(n), 2)]
        if n == 3:
            # This is the previous public reader output, with the exclusion sign.
            old = {37: [205747, -87349, 51309], 38: [-1436, -155669, 228653]}
            assert history == old[seed], history
        final = pad(body, history)
        hits = []
        for t, bits in enumerate(sheets):
            assigned = {abs(e): x ^ (e < 0) for e, x in zip(serialization, bits, strict=True)}
            assert valid(assigned, body)
            word = digits(n, t)
            for (i, j, u, v), e in names.items():
                assert (assigned[abs(e)] == (e > 0)) == ((word[i], word[j]) == (u, v))
            assigned.update(dict.fromkeys(range(len(bits)+1, len(bits)+1+2*len(history)), 0))
            if valid(assigned, final):
                hits.append(t)
            # On the same input, systematically flip a compulsory readout.
            e = abs(names[0, 1, word[0], word[1]])
            assigned[e] ^= 1
            assert not valid(assigned, body)
        assert hits == [0] + [1 << i for i in range(n)]
        print("signed", n, seed, len(bits), len(body), len(final), hits,
              "history", history, flush=True)


def address(k, row, col, z):
    # Lower site's short edge at index eight after the test begins.
    return 108 * ((3 * row + 1) * k + 5 + 18 * col + 8) + 9 + 3 * ((-z) % 3)


def amounts(a, root, modulus):
    def rise(x, y):
        return 2 * a * ((y - root) % a) if x == 0 else 0

    for x, y in product(range(a), repeat=2):
        yield from (modulus - 1, modulus - 2*((x-1) % a), 2*x, 0, 0,
                    modulus - rise(x, y-1), rise(x, y), 0, 0)


def compare_values(A, t, bits, *, released):
    M = A.M
    n = M.h
    # The supplied release is an omission at position zero. All guards
    # with that residue fire, even when their vertex is not the root.
    guards = [int(released and i % (2 * A.length) == 0) for i in range(n)]
    q = list(amounts(isqrt(n // 2), 0, M.mod)) if released else [0]*len(M.edges)
    W = M.evaluate(guards, digits(n, t), [int(released)] * n, q)
    assert valid(W, M.cnf) and valid(W, A.extra)
    v = [W[j + 1] for j in range(M.B)]
    assert v + [1-i for i in v] == list(map(int, bits))


def arithmetic(a, rows, u):
    M = Model(a, rows)
    A = Paired(M, 1)
    width, signs, chart, probes = A.matrix()
    side, length, k, extra, m = map(int, get("matrix"))
    assert (side, length, m) == (a, 1, len(chart))
    assert 18 * width + 10 <= k < 18 * width + 10 + 6 * m and (k-1) % (6*m) == 0
    columns = 3 * k * m
    assert extra == 2 * (columns - 5 * width * m)
    for index, (s, row) in enumerate(zip(signs, chart, strict=True)):
        sign, *values = map(int, next(stdin).split())
        assert (sign, set(values)) == (int(s == 1), row), (index, sign, values, s, row)

    assert list(map(int, get("release"))) == [0, address(k, *probes[0], 0)]
    observed = set()
    for _ in range(4 * (M.h * (M.h-1)//2)):
        i, j, x, y, p = map(int, get("ban"))
        assert 0 <= i < j < M.h and (x, y) in list(product(range(2), repeat=2))
        r, c, z = ban(x, y, M.digits[M.h+i][0]-1, M.digits[M.h+j][0]-1, M.B)
        assert p == address(k, len(chart)-2*M.B+r, c, z) and p < 108*columns
        assert p not in observed
        observed.add(p)
    if a == 1:
        for t in range(4):
            v, x, bits = get("lift")
            assert (int(v), int(x)) == (u, t)
            compare_values(A, t, bits, released=True)
            if u == t:
                v, bits = get("true")
                assert int(v) == u
                compare_values(A, t, bits, released=False)
    else:
        compare_values(A, 91, get("larger")[0], released=True)
    print("matrix", a, u, width, m, k, len(observed),
          "projected", 108*columns + extra, 180*columns + 2*extra, flush=True)


def main():
    raw(2)
    raw(3)
    for u in range(4):
        arithmetic(1, [[1 if u & 1 else -1], [2 if u & 2 else -2]], u)
    arithmetic(1, [[]], 4)
    arithmetic(2, [[]], 4)
    assert not stdin.read().strip()


if __name__ == "__main__":
    main()
