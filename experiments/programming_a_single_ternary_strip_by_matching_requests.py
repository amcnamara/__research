"""Compile clauses into a prescribed matching on one fixed signed strip.

For a fixed number of columns and a fixed sequence of row signs the only
clause data are swaps 12 <-> 21 at two already specified matching edges.
The vertical Boolean values themselves need no pins.  The public interfaces
are the original proper ternary clauses and old signed literal names.
"""

from itertools import product
from math import gcd

from checking_a_cycle_of_locally_complete_ternary_strips import fixture, literal, score
from retaining_a_matching_of_requested_ternary_colours import close, step

# Each number is a three-digit base-three offset triple.
RESET = (13, 18, 0, 16)
SPLIT = (0, 0, 0, 1)
MERGE = (0, 0, 10, 3)
SEND = (0, 2, 14)
WIRE = (15, 0, 0, 15)
TEST = (0, 2, 3) + WIRE + (0, 0, 2, 6) + (0, 12, 3) + WIRE
SPAN = len(TEST)
assert SPAN == 18


def digits(code, factor=1):
    return tuple(factor * d % 3 for d in (code // 9, code // 3 % 3, code % 3))


def pad(C, J):
    """Same four actual clauses per named literal as force, in one pass."""
    start = max(abs(x) for row in C for x in row) + 1
    return tuple(C) + tuple(
        (key, a * (start + 2 * i), b * (start + 2 * i + 1))
        for i, key in enumerate(J)
        for a, b in product((-1, 1), repeat=2)
    )


def verify(C, J, W):
    n = len(W)
    assert W and set(W) == set(range(1, n + 1))
    assert not score(C, W) and all(W[abs(x)] == int(x > 0) for x in J)
    D = pad(C, J)
    X = W | dict.fromkeys(range(n + 1, n + 1 + 2 * len(J)), 0)
    assert not score(D, X)
    return X


def run(start, charges, P, Q):
    live = {start}
    for row, p, q in zip(charges, P, Q, strict=True):
        T = step(*row, p, q)
        live = {y for x in live for y, _ in T[x]}
    return live


def local():
    A = (1, 1)
    Z = (0,) * 4

    def image(charges, p=Z, q=Z):
        return {
            (x, y) for x in product(range(3), repeat=2) for y in run(x, charges, p, q)
        }

    assert image(map_rows(RESET)) == {(A, A)}
    assert {(x, y) for x, y in image(map_rows([13]), [0], [0]) if A in (x, y)} == {
        (A, A)
    }
    for r, a, b in product(range(3), repeat=3):
        assert ((A, A) in image(map_rows(SPLIT), (-r % 3, 0, 0, 0), (a, b, 0, 0))) == (
            r != 0 and (a, b) == ((r + 1) % 3, r)
        )
        assert ((A, A) in image(map_rows(MERGE), (0, a, b, 0), (0, 0, -r % 3, 0))) == (
            r != 0 and (a, b) == (r, r)
        )
    for sign in (-1, 1):

        def pair(x, sign=sign):
            return (-sign * x % 3, sign * x % 3)

        up, down = (9, 4) if sign == -1 else (3, 10)
        assert run(A, map_rows([up]), [0], [0]) == {pair(1)}
        assert {x for x, y in image(map_rows([down]), [0], [0]) if y == A} == {pair(2)}
        for c in (1, 2):
            program = (0, c, 3 - c)
            assert run(A, map_rows(SEND), [0] * 3, program) == {A}
            for x, r, t in product((1, 2), repeat=3):
                P = program + Z + (0, r, (r + sign) % 3, 0) + (0,) * 7
                Q = (0,) * 7 + (t, t, 0, 0) + (0,) * 7
                out = run(pair(x), map_rows(TEST, -sign), P, Q)
                enabled = c == (1 if sign == 1 else 2)
                true = r == (2 if sign == 1 else 1)
                expected = (
                    {pair(1), pair(2)} if (enabled and true) or x == 2 else {pair(1)}
                )
                assert out == (expected if t == r else set()), (sign, c, x, r, t, out)
    print("reset, padding, two guards, flags and 32 open transitions")


def map_rows(word, factor=1):
    return [digits(v, factor) for v in word]


def design(B, signs):
    """B Boolean variables. Each row is a disjunction of just one polarity."""
    t = len(signs)
    assert B > 0 and t and set(signs) <= {1, -1}
    k = 1 + 6 * t * ((SPAN * B + 9 + 6 * t - 1) // (6 * t))
    n = 6 * t * k
    L = n // 2
    assert k >= SPAN * B + 10 and gcd(n, k + 1) == 2 and (k * (k + 1) - 2 * k) % n == 0
    U = [(2 * i + 1, 2 * i) for i in range(n)]
    V = [(1 + (k + 1) * j) % n for j in range(L)]
    Q = [U[(v + k) % n][0] for v in V]
    assert len(set(Q)) == L and all(U[v - k][0] == Q[j - k] for j, v in enumerate(V))
    d = dict.fromkeys(range(2 * n), 0)
    groups = []
    gates = []
    for i, s in enumerate(signs):
        base = 3 * k * i
        row = []
        up, down = (9, 4) if s == -1 else (3, 10)
        groups.append(
            (base + k + 4, map_rows([up]) + map_rows(TEST, -s) * B + map_rows([down]))
        )
        for j in range(B):
            a = base + 5 + SPAN * j
            groups.extend(
                [
                    (a, map_rows(SEND)),
                    (a + 8, map_rows(SPLIT)),
                    (a + 2 * k + 6, map_rows(MERGE)),
                ]
            )
            row.append(
                tuple(
                    Q[v]
                    for v in (
                        a + 1,
                        a + 2,
                        a + 8,
                        a + 9,
                        a + k + 7,
                        a + k + 8,
                        a + 2 * k + 8,
                    )
                )
            )
            d[Q[a + 8]], d[Q[a + 9]] = 2, s % 3
        gates.append(row)
    offset = []
    for a, rows in sorted(groups) + [(L, [])]:
        length = a - len(offset)
        assert length >= 4
        offset.extend(map_rows(RESET + (13,) * (length - 4)))
        offset.extend(rows)
    for v, (u, w, h) in zip(V, offset, strict=True):
        d[U[v - k - 1][1]], d[U[v - 1][1]], d[U[v][0]] = u, w, h
    assert sum(d.values()) % 3 == 0
    return k, U, V, Q, d, gates


def prescribe(gates, Q, signs, rows):
    """Rows are zero-based column sets. An empty row forbids every word."""
    H = dict.fromkeys(Q, 0)
    for row, s, active in zip(gates, signs, rows, strict=True):
        assert set(active) <= set(range(len(row)))
        for j, (a, b, *free) in enumerate(row):
            c = 1 if (j in active) == (s == 1) else 2
            H[a], H[b] = c, 3 - c
            for e in free:
                del H[e]
    return H


def values(gates, bits):
    result = {}
    for row in gates:
        for (_, _, a, b, c, d, y), bit in zip(row, bits, strict=True):
            assert bit in (0, 1)
            r = bit + 1
            result.update({a: (r + 1) % 3, b: r, c: r, d: r, y: 3 - r})
    return result


def encode(B, signs, rows, seed):
    k, U, _V, Q, d, gates = design(B, signs)
    H = prescribe(gates, Q, signs, rows)
    C, K = fixture(len(U), k, d, Q[0], Q[2], seed)
    J = [literal(K, e, t) for e, t in H.items()]
    bits = [[literal(K, g[-1], t) for t in (2, 1)] for g in gates[-1]]
    return C, J, bits


def monotone(B, F):
    """Compile arbitrary signed CNF, including unit and empty rows."""
    # The two rails are (x, not x). The last two sets of rows make
    # both true and both false impossible.
    pos = [{2 * (abs(x) - 1) + int(x < 0) for x in clause} for clause in F]
    dual = [{2 * j, 2 * j + 1} for j in range(B)]
    return 2 * B, [1] * (len(F) + B) + [-1] * B, pos + dual + dual


def evaluate(bits, signs, rows):
    return all(
        any(bits[j] == int(s > 0) for j in row)
        for s, row in zip(signs, rows, strict=True)
    )


def replay():
    for B, signs in ((1, (1,)), (2, (-1, 1)), (3, (1, -1, 1))):
        k, U, V, Q, d, gates = design(B, signs)
        count = len(signs) * B
        hits = 0
        for mask in range(1 << count):
            rows = [
                {j for j in range(B) if mask >> (B * i + j) & 1}
                for i in range(len(signs))
            ]
            H = prescribe(gates, Q, signs, rows)
            for bits in product((0, 1), repeat=B):
                X = H | values(gates, bits)
                ok = close(V, U, k, d, X)
                assert ok == evaluate(bits, signs, rows)
                hits += ok
        print("direct", B, signs, len(U), count, hits)


if __name__ == "__main__":
    local()
    replay()
