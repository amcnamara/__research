"""Exact Pfaffian contraction for symmetric rank-three updates sharing planes."""

from itertools import combinations, product
from random import Random

from isolated_words_from_private_linear_fibers import basis, combine, invertible
from learning_pfaffian_signs_on_actual_matchings import inv8, mul8
from reading_private_fibers_across_low_rank_cuts import det, extend, inverse, matmul


def outer(u, v, p):
    return [v if (u >> i) & 1 else 0 for i in range(p)]


def plus(*rows):
    result = list(rows[0])
    for more in rows[1:]:
        result = [a ^ b for a, b in zip(result, more)]
    return result


def component(l, a, b, p):
    return plus(outer(l, l, p), outer(a, b, p), outer(b, a, p))


class Exterior:
    def __init__(self, dimension):
        self.width = 1 << dimension
        self.zero = (0,) * self.width

    def scalar(self, c):
        return (c,) + self.zero[1:]

    def add(self, a, b):
        return tuple(x ^ y for x, y in zip(a, b))

    def scale(self, c, a):
        return tuple(mul8(c, x) if x else 0 for x in a)

    def mul(self, a, b):
        result = [0] * self.width
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    if v and not i & j:
                        result[i | j] ^= mul8(u, v)
        return tuple(result)


def regular_pfaffian(ring, matrix, t):
    """Compute at t when the scalar part has full rank."""
    M = [row.copy() for row in matrix]
    n = len(M)
    for i in range(0, n, 2):
        M[i][i+1] = M[i+1][i] = ring.add(M[i][i+1], ring.scalar(t))
    value = ring.scalar(1)
    for i in range(0, n, 2):
        k = next((j for j in range(i+1, n) if M[i][j][0]), None)
        if k is None:
            return None
        if k != i+1:
            M[k], M[i+1] = M[i+1], M[k]
            for row in M:
                row[k], row[i+1] = row[i+1], row[k]
        pivot = M[i][i+1]
        value = ring.mul(value, pivot)
        inv = ring.scale(inv8(mul8(pivot[0], pivot[0])), pivot)
        for j in range(i+2, n):
            for k in range(j+1, n):
                correction = ring.add(ring.mul(M[i+1][j], M[i][k]),
                                      ring.mul(M[i][j], M[i+1][k]))
                M[j][k] = M[k][j] = ring.add(M[j][k], ring.mul(inv, correction))
    return value


def pfaffian(ring, M):
    # Interpolation at zero handles a singular unperturbed scalar part.
    points = []
    for t in range(1, 256):
        value = regular_pfaffian(ring, M, t)
        if value is not None:
            points.append((t, value))
        if len(points) == len(M)//2 + 1:
            break
    assert len(points) == len(M)//2 + 1
    result = ring.zero
    for t, value in points:
        weight = 1
        for s, _ in points:
            if s != t:
                weight = mul8(weight, mul8(s, inv8(t ^ s)))
        result = ring.add(result, ring.scale(weight, value))
    return result


def plane_split(A, updates, face):
    p = len(A)
    terms, defects = [], []
    for C, bit in zip(updates, face):
        if bit == 0:
            continue
        if bit == 1:
            A = plus(A, C)
            continue
        l = sum((row & (1 << i)) for i, row in enumerate(C))
        Q = plus(C, outer(l, l, p))
        uv = basis(Q)
        if not uv:
            if not l:
                return None
            terms.append(l)
            continue
        u, v = uv
        assert plus(outer(u, v, p), outer(v, u, p)) == Q
        if not l:
            terms.extend([u, v])
        elif l in (u, v, u^v):
            terms.append(l)
            other = u if u != l else v
            A = plus(A, outer(other, other, p))
        else:
            A = plus(A, outer(l, l, p))
            defects.append((l, u, v))
    Z = []
    for _, u, v in defects:
        if len(basis(Z + [u, v])) == len(Z)+2:
            Z.extend((u, v))
    words = {combine(Z, i): i for i in range(1 << len(Z))}
    forms = [(x, 0, 0) for x in terms]
    for l, u, v in defects:
        a = next(x for x in (u, v, u^v) if x in words)
        b = u if u != a else v
        forms.append((l, words[a], b))
    return A, Z, forms


def read(A, updates, face):
    data = plane_split(A, updates, face)
    if data is None:
        return 0
    A, Z, forms = data
    p = len(A)
    ring = Exterior(len(Z))
    total = 0
    for mask in range(1 << len(Z)):
        factors = forms + [(x, 0, 0) for j, x in enumerate(Z) if (mask >> j) & 1]
        n = p + len(factors)
        monomers = [(row >> i) & 1 for i, row in enumerate(A)] + [0]*len(factors)
        if n % 2:
            monomers.append(1)
            n += 1
        M = [[ring.zero for _ in range(n)] for _ in range(n)]
        for i, j in combinations(range(n), 2):
            base = (A[i] >> j) & 1 if j < p else 0
            M[i][j] = M[j][i] = ring.scalar(base ^ (monomers[i] & monomers[j]))
        for j, (l, a, b) in enumerate(factors, p):
            for i in range(p):
                value = list(ring.scalar((l >> i) & 1))
                if (b >> i) & 1:
                    for k in range(len(Z)):
                        value[1 << k] = (a >> k) & 1
                M[i][j] = M[j][i] = tuple(value)
        total ^= pfaffian(ring, M)[mask]
    assert total in (0, 1)
    return total


def value(A, updates, word):
    M = A
    for C, x in zip(updates, word):
        if x:
            M = plus(M, C)
    return invertible(M)


def grid(side):
    h = side*side
    t = h//2
    B = []
    for i in range(h):
        r, c = divmod(i, side)
        B.append(sum(1 << j for j in range(h)
                     if sum(abs(a-b) for a, b in zip((r, c), divmod(j, side))) == 1)
                 ^ ((1 << i) if i == t else 0))
    A = [1 << i for i in range(h)] + [0]
    updates = [component(1 << i, 1 << h, B[i], h+1) for i in range(h)]
    return A, updates, t


def cross_rank_controls():
    A, updates, _ = grid(3)
    p = len(A)
    h = p-1
    B = [[(updates[j][h] >> i) & 1 for j in range(h)] for i in range(h)]
    rng = Random(43922)
    checks = 0
    for broken in (None, 3, 4):
        for attempt in range(100):
            ref = [2 if not attempt and broken is None else rng.randrange(2, 8) for _ in range(h)]
            if broken is not None:
                ref[broken] = 1
            M = [[(v >> j) & 1 for j in range(p)] for v in A]
            for a, C in zip(ref, updates):
                for i, v in enumerate(C):
                    for j in range(p):
                        if (v >> j) & 1:
                            M[i][j] ^= a
            if det(M):
                break
        else:
            raise AssertionError("no invertible reference reached")
        readout = matmul([row[:h] for row in inverse(M)[:h]], B)
        for mask in range(1 << h):
            inside = [i for i in range(h) if (mask >> i) & 1]
            outside = sorted(set(range(h))-set(inside))
            def rank(a):
                return len(extend([[a[i][j] for j in outside] for i in inside]))
            assert rank(readout) >= rank(B)-3
            checks += 1
    return checks


def cyclic_clause_controls(clauses):
    m = len(clauses)
    uses = {}
    for c, clause in enumerate(clauses):
        for j, x in enumerate(clause):
            uses.setdefault(x, []).append(3*c+j)
    edges = [pair for pair in uses.values() if len(pair) == 2]
    assert all(len(js) <= 2 for js in uses.values())
    p = 2*m + len(edges)
    consistent, planes = [[] for _ in clauses], [set() for _ in clauses]
    for d in range(1, 1 << (3*m)):
        C = [0]*p
        hit = []
        for c in range(m):
            a, b, z = [(d >> (3*c+j)) & 1 for j in range(3)]
            u, v = a ^ b, a ^ z
            if u or v:
                hit.append((c, u | (v << 1)))
            C[2*c] = (u | (v << 1)) << (2*c)
            C[2*c+1] = (v | ((u^v) << 1)) << (2*c)
        cut = 0
        for e, (i, j) in enumerate(edges, 2*m):
            cut_bit = ((d >> i) ^ (d >> j)) & 1
            C[e] = cut_bit << e
            cut += cut_bit
        rank = len(basis(C))
        assert rank == 2*len(hit)+cut
        if rank <= 3 and hit:
            (c, value), = hit
            if not cut:
                consistent[c].append(value)
            else:
                diag = sum(row & (1 << i) for i, row in enumerate(C))
                plane = tuple(basis(plus(C, outer(diag, diag, p))))
                assert len(basis([(v >> (2*c)) & 3 for v in plane])) == 2
                planes[c].add(plane)
    assert all(len(basis(vals)) == 1 for vals in consistent)
    for family in product(*planes):
        assert len(basis([u for plane in family for u in plane])) == 2*m
    return (1 << (3*m))-1


def main():
    rng = Random(614513)
    faces = 0
    for p in (3, 4, 5):
        A = [0]*p
        for i in range(p):
            for j in range(i, p):
                if rng.randrange(2):
                    A[i] |= 1 << j
                    A[j] |= 1 << i
        for controls in [[(1, 2, 4), (1, 2, 4), (4, 1, 2)],
                         [(2, 0, 0), (0, 2, 4), (6, 2, 4)],
                         [(1, 2, 4), (2, 1, 4), (0, 0, 0)]]:
            C = [component(l, a, b, p) for l, a, b in controls]
            truth = {g: value(A, C, g) for g in product((0, 1), repeat=3)}
            for f in product((-1, 0, 1), repeat=3):
                assert read(A, C, f) == (sum(t for g, t in truth.items()
                                             if all(b < 0 or b == x for b, x in zip(f, g))) % 2)
                faces += 1
    # Two independent planes can both contribute paired vectors.
    p = 6
    A = [0]*p
    C = [component(1, 2, 4, p), component(8, 16, 32, p)]
    assert len(plane_split(A, C, (-1,-1))[1]) == 4 and read(A, C, (-1,-1)) == 1
    for _ in range(8):
        C = [component(*(rng.randrange(32) for _ in range(3)), 5) for _ in range(4)]
        A = plus(component(*(rng.randrange(32) for _ in range(3)), 5),
                 component(*(rng.randrange(32) for _ in range(3)), 5))
        truth = {g: value(A, C, g) for g in product((0, 1), repeat=4)}
        for i in range(5):
            f = [-1]*4
            if i < 4:
                f[i] = 1
            assert read(A, C, f) == (sum(v for g, v in truth.items() if i == 4 or g[i]) % 2)
            faces += 1
    A, C, t = grid(2)
    assert [g for g in product((0, 1), repeat=4) if value(A, C, g)] == [
        tuple(int(i == t) for i in range(4))]
    for i in range(4):
        f = [-1]*4
        f[i] = 1
        assert read(A, C, f) == int(i == t)
    ranks = cross_rank_controls()
    directions = cyclic_clause_controls([(0, 1, 2), (0, 1, 3)])
    directions += cyclic_clause_controls([(0, 1, 3), (1, 2, 4), (2, 0, 5)])
    print(f"{faces} exact face parities, one independent-plane product, "
          f"four grid guard readouts, {ranks} normalized grid cut bounds and "
          f"{directions} complete-encoding directions.")


if __name__ == "__main__":
    main()
