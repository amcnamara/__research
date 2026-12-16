"""Fixed positive matchings with one solution for each right side.
Expose its signed history. The reader is not given these construction data.
"""

from dataclasses import dataclass
from itertools import combinations, pairwise
from math import isqrt
from random import Random

from choosing_a_pair_without_finding_a_propagation_witness import parity
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import avoid
from keeping_the_same_signed_matching_through_the_last_pair_reply import Setup

RULER = (0, 1, 4, 10, 12)
# Each tuple gives u,v and their required values for the row to fire.
TRIGGERS = (
    (0, 1, 1, 0),
    (1, 2, 1, 0),
    (2, 0, 1, 1),
    (0, 3, 0, 0),
    (3, 4, 1, 0),
    (4, 0, 1, 0),
    (1, 3, 0, 0),
    (2, 4, 1, 1),
)


def inverse(A):
    n = len(A)
    B = {}
    for i, a in enumerate(A):
        u, r = a, 1 << i
        while u:
            k = u.bit_length() - 1
            if k not in B:
                B[k] = (u, r)
                break
            v, s = B[k]
            u ^= v
            r ^= s
        if not u:
            return
    D = []
    for i in range(n):
        u, r = 1 << i, 0
        while u:
            v, s = B[u.bit_length() - 1]
            u ^= v
            r ^= s
        D.append(r)
    return D


def distance(D):
    """Exact minimum weight over the sums of one through four rows."""
    U = [0, *D, *[i ^ j for i, j in combinations(D, 2)]]
    return min((a ^ b).bit_count() for a, b in combinations(U, 2))


def support(v):
    while v:
        a = v & -v
        yield a.bit_length() - 1
        v ^= a


def act(D, v):
    t = 0
    for i in support(v):
        t ^= D[i]
    return t


def example(n, attempts):
    # A deterministic finite sample. The existence proof uses a larger pool.
    assert n >= 25
    rng = Random(1532 + n)
    best = -1
    for _ in range(attempts):
        table = [[] for _ in range(n)]
        for _ in range(5):
            p = list(range(n))
            while True:
                rng.shuffle(p)
                if all(i not in R for i, R in zip(p, table, strict=True)):
                    break
            for i, R in zip(p, table, strict=True):
                R.append(i)
        A = [sum(1 << i for i in row) for row in table]
        if any((a & b).bit_count() >= 3 for a, b in combinations(A, 2)):
            continue
        D = inverse(A)
        if D:
            d = distance(D)
            if d > best:
                res = A, D, d
                best = d
    assert best > 0
    return res


@dataclass
class Design:
    A: list
    forms: list
    gates: list
    markers: list


def design(A):
    n = len(A)
    assert n >= 25 and all(x.bit_count() == 5 and x < 1 << n for x in A)
    forms = [0] + [1 << i for i in range(3 * n)]
    index = {v: i for i, v in enumerate(forms)}
    gates = []
    markers = []

    def add(x, y):
        v = forms[x] ^ forms[y]
        assert v
        if v not in index:
            w = len(forms)
            gates.append((x, y, w))
            index[v] = w
            forms.append(v)
        return index[v]

    for band in range(3):
        for i, R in enumerate(A):
            X = [1 + n * band + j for j in support(R)]
            Y = [1 + n * ((band + 1) % 3) + (i + j) % n for j in RULER]
            for r, s, a, b in TRIGGERS:
                u, v = Y[r], Y[s]
                w = add(add(X[0], u), v)
                for j in X[1:]:
                    w = add(w, j)
                markers.append((w, u, v, a, b, n * band + i))
    assert len({w for w, *_ in markers}) == len(markers)
    return Design(A, forms, gates, markers)


def build(D, source):
    n = len(D.A)
    assert 0 <= source < 1 << (3 * n)
    P = {i: [] for i in range(1, len(D.forms))}
    fixed = {}
    taps = []
    k = 1
    # First 3n independent choices. An unpinned lexicographic minimum
    # chooses zero here and keeps the first site free until the final triples.
    for i in range(1, 3 * n + 1):
        P[i].append(-k)
        fixed[k + 1] = fixed[k + 2] = 1
        k += 3
    for gate in D.gates:
        for t in parity(gate, 0):
            for j in t:
                P[abs(j)].append(k if j > 0 else -k)
                k += 1
    for w, u, v, a, b, t in D.markers:
        assert len(P[w]) == 4
        pos = (source >> t & 1) ^ a ^ b
        # Position the two neighbour occurrences at fixed displacements.
        m = k + 5
        fixed[k] = fixed[k + 1] = fixed[k + 6] = fixed[k + 7] = 1
        P[w][2:2] = [k + 2, m if pos else -m, k + 8]
        P[u].append(k + 3 if a == 0 else -k - 3)
        P[v].append(k + 4 if b == 0 else -k - 4)
        taps.append(m)
        k += 9
    for p in P.values():
        p.insert(0, k)
        p.append(-k - 1)
        fixed[k + 2] = 0
        k += 3
    # H=2*(16t)^2, 3 divides t, so this is also a complete matching size.
    H = 4608 * (isqrt((k - 2) // 4608) + 1) ** 2
    fixed.update(dict.fromkeys(range(k, H + 1), 1))
    active = len(P)
    J = []
    first, second = P[1][:2]
    for i, c in fixed.items():
        dev = -i if c else i
        J.extend((avoid(dev, -first), avoid(dev, second)))
    # Keep the eight paths belonging to one source bit consecutive.
    marked = {w for w, *_ in D.markers}
    names = (
        list(range(1, 3 * n + 1))
        + [w for w, *_ in D.markers]
        + [i for i in P if i > 3 * n and i not in marked]
    )
    # Give each path its closing triple in exactly that same order.
    begins = [P[i][0] for i in P]
    assert len(names) == active and names[0] == 1
    for i, start in zip(names, begins, strict=True):
        P[i][0], P[i][-1] = start, -start - 1
    for i in names:
        J.extend(avoid(a, -b) for a, b in pairwise(P[i]))
    assert len(J) < 2 * H
    return Setup(H, n, tuple(J), P, fixed, tuple(taps))
