from itertools import combinations, product

from checking_the_signed_ternary_square_witness import (
    C,
    I,
)
from checking_the_signed_ternary_square_witness import Random as Random
from checking_the_signed_ternary_square_witness import printed_rows as printed_rows
from checking_the_signed_ternary_square_witness import transformed as transformed


def neg(A):
    T = []

    def emit(u, v, p):
        e = len(T) // 3
        T.extend((3 * u + i, 3 * v + p[i], e) for i in range(3))

    for u in range(len(A)):
        v = A.index(u)
        emit(
            u,
            v,
            [(v % 2 + (1 - 2 * int(v == 0)) * (x - 2 * (u % 2))) % 3 for x in range(3)],
        )
    for k in range(len(A) // 2):
        for i, j in product(range(2), repeat=2):
            emit(2 * k + i, 2 * k + j, C if i == j == 0 else I)
    return T


HIT = [10, 3, 7, 19, 11, 2, 16, 4, 18, 0, 12, 17, 6, 9, 8, 1, 13, 14, 15, 5]
MISS = [3, 10, 15, 5, 14, 8, 12, 0, 11, 2, 6, 13, 9, 4, 1, 7]
SMALL = [11, 6, 0, 7, 10, 1, 9, 5, 2, 4, 3, 8]
FOUR = [
    19,
    3,
    7,
    12,
    1,
    2,
    18,
    8,
    4,
    16,
    23,
    20,
    11,
    14,
    21,
    10,
    13,
    22,
    9,
    17,
    0,
    5,
    6,
    15,
]


def cover(A, D, k):
    H = len(A)
    return [a + (j + int(a in D)) % k * H for j in range(k) for a in A]


def insert(A, e, op, ip):
    a = e // 2
    b = A.index(e) // 2
    old = len(A)
    assert a != b
    # Positions a,b become the first and last of four; c,d are inserted.
    c, d = old // 2, old // 2 + 1
    tail = [2 * a + 1 - e % 2, 2 * b, 2 * b + 1]
    head = [2 * a, 2 * a + 1, 2 * b + 1 - A.index(e) % 2]
    dct = dict(enumerate(A))
    remap = {tail[op[i]]: v for i, v in enumerate([2 * d + 1, 2 * b, 2 * b + 1])}
    B = [-1] * (old + 4)
    for h, u in dct.items():
        if h not in head and u != e:
            B[h] = remap.get(u, u)
    for i, v in enumerate([2 * a, 2 * a + 1, 2 * c]):
        B[v] = A[head[ip[i]]]
    B[2 * c + 1] = 2 * a
    B[2 * d], B[2 * d + 1] = 2 * a + 1, 2 * c
    B[2 * b], B[2 * b + 1] = 2 * c + 1, 2 * d
    assert sorted(B) == list(range(old + 4))
    return B


def host(r):
    def v(i, j):
        return (i % r) * r + j % r

    A = [
        t
        for i in range(r)
        for j in range(r)
        for t in (2 * v(i - 1, j), 2 * v(i, j - 1) + 1)
    ]
    return insert(A, 2 * v(2, 2 % r), (0, 1, 2), (0, 1, 2))


def trivial(A):
    n = len(A) // 2
    V = [set() for _ in range(n)]
    for j, u in enumerate(A):
        V[j // 2].add(u)
        V[u // 2].add(u)
    seen = {0}
    L = [0]
    pivot = {}
    for i in L:
        for u in V[i]:
            j = u // 2 ^ (A.index(u) // 2) ^ i
            if j not in seen:
                seen.add(j)
                L.append(j)
                pivot[j] = u
    if len(L) < n:
        return False
    H = [0 if e in pivot.values() else 1 << e for e in range(len(A))]
    for j in L[:0:-1]:
        for e in V[j]:
            H[pivot[j]] ^= 0 if e == pivot[j] else H[e]
    if len(set(H)) != len(A) or 0 in H:
        return False
    stars = set(frozenset(u) for u in V)
    seen = {}
    for i, j in combinations(range(len(A)), 2):
        h = H[i] ^ H[j]
        for k, l in seen.get(h, ()):
            if frozenset((i, j, k, l)) not in stars:
                return False
        seen.setdefault(h, []).append((i, j))
    return True
