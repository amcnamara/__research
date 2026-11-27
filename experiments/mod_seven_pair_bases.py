"""Exact routed switch, finite-field normalization and signed-boundary controls."""

from itertools import combinations, product
from math import prod


def add(x, y):
    return (x % 7 + y % 7) % 7 + 7*((x//7 + y//7) % 7)


def mul(x, y):
    # a+b*t, t^2=3 over F7
    return (x*y + 3*(x//7)*(y//7)) % 7 + 7*((x % 7*(y//7) + x//7*(y % 7)) % 7)


def times(xs):
    val = 1
    for x in xs:
        val = mul(val, x)
    return val


inv = {x: next(y for y in range(1, 49) if mul(x, y) == 1) for x in range(1, 49)}
root = {x: next(y for y in range(1, 49) if mul(y, y) == x) for x in range(1, 7)}


def norm(matrix):
    a, b, c, d = matrix
    qi = times([c, d, inv[a], inv[b]])
    qj = times([b, d, inv[a], inv[c]])
    left = root[qi]
    right = times([d, inv[a], inv[left]])
    assert mul(right, right) == qj
    eq, uneq = a, mul(c, inv[left])
    for i, j in product(range(2), repeat=2):
        rebuilt = times([left if i else 1, right if j else 1, uneq if i ^ j else eq])
        assert rebuilt == matrix[2*i+j]
    return left, right, eq, uneq


def tables_and_identity():
    matrices = list(product(range(1, 7), repeat=4))
    for matrix in matrices:
        norm(matrix)
    for d in range(3, 9):
        full = (1 << d)-1
        for u in range(1 << d):
            v = full^u
            support = {u, v}
            alpha, beta = u^1, v^1
            terms = [int(alpha^(1 << j) in support and beta^(1 << j) in support)
                     for j in range(d)]
            assert terms == [1]+[0]*(d-1)
    return len(matrices)


def cut_sum(n, edges, unaries, mark=None):
    result = 0
    for word in product(range(2), repeat=n):
        if mark and word[mark[0]] != mark[1]:
            continue
        weight = prod(h for h, bit in zip(unaries, word) if bit)
        for u, v, matrix in edges:
            weight *= matrix[2*word[u]+word[v]]
        result = (result+weight) % 7
    return result


def boundary_expansion(n, edges, unaries, mark=None):
    sites = unaries.copy()
    pairs = []
    for i, j, matrix in edges:
        a, b, eq, neq = norm(matrix)
        sites[i] = mul(sites[i], a)
        sites[j] = mul(sites[j], b)
        alpha = mul(4, add(eq, neq))
        beta = mul(4, add(eq, mul(6, neq)))
        pairs.append((i, j, alpha, beta))
    if any(sign not in (1, 6) for sign in sites):
        return None
    target = sum((sign == 6) << i for i, sign in enumerate(sites))

    def boundary(wanted):
        ans = 0
        for subset in range(1 << len(edges)):
            degree_parity = 0
            weight = 1
            for e, (u, v, alpha, beta) in enumerate(pairs):
                if subset >> e & 1:
                    degree_parity ^= (1 << u) ^ (1 << v)
                    weight = mul(weight, beta)
                else:
                    weight = mul(weight, alpha)
            if degree_parity == wanted:
                ans = add(ans, weight)
        return mul(pow(2, n, 7), ans)

    z = boundary(target)
    if mark:
        i, actual = mark
        z = mul(4, add(z, mul(6 if actual else 1, boundary(target ^ (1 << i)))))
    return z


def balanced_controls():
    mats = [(1, 2, 2, 1), (1, 1, 1, 1), (1, 6, 6, 1), (2, 5, 5, 2)]
    checked = 0
    k4 = list(combinations(range(4), 2))
    for choice in range(12):
        edges = []
        fields = [1, 1, 1, 1]
        for e, (i, j) in enumerate(k4):
            base = mats[(choice+e) % (len(mats) if choice % 2 else 1)]
            x, y = 1+(choice+e) % 6, 1+(choice+2*e+1) % 6
            matrix = tuple((w * x**a * y**b) % 7
                           for (a, b), w in zip(product(range(2), repeat=2), base))
            fields[i] = fields[i]*pow(x, -1, 7) % 7
            fields[j] = fields[j]*pow(y, -1, 7) % 7
            edges.append((i, j, matrix))
        for sign_mask in range(16):
            lambdas = [(f if not sign_mask >> i & 1 else -f) % 7 for i, f in enumerate(fields)]
            for mark in (None, (0, 0), (0, 1)):
                assert cut_sum(4, edges, lambdas, mark) == boundary_expansion(4, edges, lambdas, mark)
                checked += 1
            lambdas[0] = 2*lambdas[0] % 7
            assert boundary_expansion(4, edges, lambdas) is None
    return checked


def switch(x, y, m, h):
    return sum(pow(2, (x != c)+m*(y != c), 7)*h**c for c in (0, 1)) % 7


def routed_control():
    pair = tuple(switch(a, b, 1, 3) for a, b in product(range(2), repeat=2))
    directed = tuple(switch(a, b, 2, 3) for a, b in product(range(2), repeat=2))
    assert pair == (6, 1, 1, 0) and directed == (4, 3, 0, 4)
    unit = (1, 2, 2, 1)
    edges = list(combinations(range(4), 2))
    core = [(i, j, unit) for i, j in edges]
    expanded = [(3*i+j, 3*i+(j+1) % 3, directed) for i in range(4) for j in range(3)]
    slot = [3*i for i in range(4)]
    for i, j in edges:
        expanded.append((slot[i], slot[j], unit))
        slot[i] += 1
        slot[j] += 1
    fields = [6, 6, 1, 1]
    fields_expanded = [v for f in fields for v in (f, 1, 1)]
    counts = []
    for mark in (None, (0, 0), (0, 1)):
        small = boundary_expansion(4, core, fields, mark)
        large = cut_sum(12, expanded, fields_expanded, mark)
        assert large == pow(4, 12, 7)*small % 7
        counts.append(large)
    # Test 2SAT opposite-corner logic through the actual product support.
    for n in (3, 5):
        feasible = [w for w in product(range(2), repeat=n)
                    if all(directed[2*w[i] + w[(i+1) % n]] for i in range(n))]
        assert feasible == [(0,)*n, (1,)*n]
    for bits in product(range(2), repeat=3):
        center = sum(6**c * prod(unit[2*x+c] for x in bits) for c in (0, 1))
        pairs = prod(pair[2*x+y] for x, y in combinations(bits, 2))
        assert (center*pairs) % 7 == (2 if sum(bits) == 1 else 0)
    return counts


if __name__ == "__main__":
    print("full-support matrices and sparse copy identities", tables_and_identity())
    print("balanced marked and unmarked field sums", balanced_controls())
    print("oriented-cycle K4 total, marked-zero and marked-one residues", routed_control())
