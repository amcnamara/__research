"""Read the signed source, score extensions and verify the supplied affine history.

The solver sees proper signed triples only. The regression checks use exact
rationals. The finite spectral examples use exact integer spectral clusters
or a rational approximation to an irrational projector as indicated below.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import ceil
from random import Random

import numpy as np
import sympy as sp

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity


def bit(x, j):
    return x >> (j-1) & 1


def violated(c, x):
    return all(bit(x, abs(a)) == (a < 0) for a in c)


def sparse_reads(U):
    """Small list of row weights. U is a rational matrix with independent columns."""
    n, k = U.shape
    assert k >= 1 and U.rank() == k
    G = U.T*U
    rows = [U.row(i) for i in range(n)]
    wt, total = [sp.Integer(1)]*n, [0]*n
    for _ in range(n*n):
        c = [(v/sum(wt) + sp.Rational(1, n))/2 for v in wt]
        A, level = sp.zeros(k), -sp.Integer(k)
        weights = [0]*n
        for j in range(6*k):
            old = (G*(A-level*G).inv()).trace()
            assert old <= 1
            level += sp.Rational(1, 3)
            Y = (A-level*G).inv()
            J = Y*G*Y/((G*Y).trace()-old)-Y
            i = next(i for i, v in enumerate(rows) if (v*J*v.T)[0] >= c[i])
            t = ceil(1/c[i])
            A += t * rows[i].T * rows[i]
            weights[i] += t
            assert (G*(A-level*G).inv()).trace() <= old
        D = sp.diag(*weights) / k
        assert (U.T*D*U-G).is_positive_definite
        assert sum(w*d for w, d in zip(c, D.diagonal())) <= 12
        for i in range(n):
            total[i] += D[i, i]
            wt[i] *= 1+D[i, i]/(12*n)
        yield D
    assert max(total) <= 72*n*n


def centers(U, ds):
    seen = set()
    for d in ds:
        fit = U*(U.T*d*U).inv() * U.T*d
        sub = [i for i in range(U.rows) if d[i, i]]
        assert len(sub) <= 6*U.cols
        for signs in product((1, -1), repeat=len(sub)):
            z = fit[:, sub] * sp.Matrix(signs)
            key = tuple(int(bool(u < 0)) for u in z)
            if key not in seen:
                seen.add(key)
                yield key


def regression_check():
    U = sp.Matrix([[2, 1], [1, 1], [1, -2], [2, -1], [3, 1], [0, -1], [-1, 1]])
    ds = list(sparse_reads(U))
    I = sp.eye(U.rows)
    P = U*(U.T*U).inv()*U.T
    fits = [U*(U.T*d*U).inv()*U.T*d for d in ds]
    ratios = []
    for y in product((-1, 1), repeat=U.rows):
        s = sp.Matrix(y)
        residual = ((I-P)*s).dot((I-P)*s)
        loss = min((f*s-s).dot(f*s-s) for f in fits)
        assert loss <= 73*residual
        if residual:
            ratios.append(loss/residual)
    print("rational fits", len(ds), "support", max(sum(bool(a) for a in d.diagonal())
          for d in ds), "all signs", len(ratios), "worst", max(ratios))


def affine_point(x, columns, rows):
    """Solve rows a_0 xor (a*x) = 0 in one affine cube, or decline."""
    pivots = {}
    for row in rows:
        y = (row & 1) ^ parity((row >> 1) & x)
        for j, v in enumerate(columns):
            if parity((row >> 1) & v):
                y |= 2 << j
        while y > 1 and (i := y.bit_length()) in pivots:
            y ^= pivots[i]
        if y == 1:
            return None
        if y:
            pivots[y.bit_length()] = y
    sol = 0
    for i in sorted(pivots):
        row = pivots[i]
        if parity(sol & (row >> 1)) != row & 1:
            sol |= 1 << (i-2)
    for j, v in enumerate(columns):
        if sol >> j & 1:
            x ^= v
    assert all(parity((u >> 1) & x) == u & 1 for u in rows)
    return x


def scramble(n, clauses, seed):
    rng = Random(seed)
    names = [0]+rng.sample(range(1, n+1), n)
    signs = [rng.choice((-1, 1)) for _ in names]
    def lit(j):
        return names[abs(j)] * signs[abs(j)] * (1 if j > 0 else -1)
    return tuple(tuple(lit(a) for a in rng.sample(c, 3))
                 for c in rng.sample(clauses, len(clauses)))


def pairs(n, clauses):
    """Parse two complementary failures at a degree-two site."""
    on = defaultdict(list)
    for c in clauses:
        assert len(c) == len(set(map(abs, c))) == 3
        for x in c:
            on[abs(x)].append(c)
    out = {}
    for i, rows in sorted(on.items()):
        if len(rows) != 2:
            continue
        f, g = rows
        if set(f) != {-j for j in g} or out.keys() & set(map(abs, f)):
            continue
        a, b = sorted((j for j in f if abs(j) != i), key=abs)
        l = i if i in f else -i
        out[i] = (abs(a), abs(b), int(a*b < 0), int(l*a > 0))
    anchors = sorted(set(range(1, n+1)) - out.keys())
    return anchors, out, [c for c in clauses if not out.keys() & set(map(abs, c))]


def fiber(x, exposed):
    free = []
    for l, (i, j, color, label) in exposed.items():
        assert not bit(x, l)
        if bit(x, i) ^ bit(x, j) == color:
            x |= (bit(x, i) ^ label) << (l-1)
        else:
            free.append(1 << (l-1))
    return x, free


def adjacency(anchors, exposed):
    M = sp.zeros(len(anchors))
    for i, j, color, _ in exposed.values():
        a, b = anchors.index(i), anchors.index(j)
        M[a, b] += (-1)**color
        M[b, a] = M[a, b]
    return M


def projector(M, split, scale, power, rank):
    """Rational approximation to the part of M above split."""
    I = sp.eye(M.rows)
    Z = I+(split*I-M)/scale
    P = (I+Z**power).inv()
    B = sp.zeros(M.rows, 0)
    R = P.copy()
    for j in range(rank):
        c = max(range(M.rows), key=lambda i: R[:, i].dot(R[:, i]))
        B = B.row_join(P[:, c])
        R = P-B*(B.T*B).inv()*B.T*P
    return B


def ball(x, core, radius):
    c = next((c for c in core if violated(c, x)), None)
    if c is None:
        return x
    if radius:
        for j in c:
            w = ball(x ^ (1 << (abs(j)-1)), core, radius-1)
            if w is not None:
                return w
    return None


def read(n, clauses, split, scale, power, rank, radius):
    a, e, core = pairs(n, clauses)
    M = adjacency(a, e)
    U = projector(M, split, scale, power, rank)
    ds = list(sparse_reads(U))
    nearest = []
    for c in centers(U, ds):
        x = sum(v << (j-1) for j, v in zip(a, c))
        for r in range(radius+1):
            w = ball(x, core, r)
            if w is not None:
                nearest.append((r, w))
                break
    if not nearest:
        return None
    d, w = min(nearest)
    x, free = fiber(w, e)
    assert not any(violated(c, x) for c in clauses)
    return x, free, d


def cell():
    # One negative edge of K4, with irrational top line. Neither
    # constant word passes the anchor constraints.
    clauses = []
    n = 4
    for i, j in combinations(range(1, 5), 2):
        n += 1
        c = (i, -j if (i, j) == (1, 2) else j, -n)
        clauses += [c, tuple(-v for v in c)]
    clauses += [(1, 2, 4), (-1, -2, -4), (-1, -2, 4), (-1, 2, -4),
                (1, 2, -4), (-2, -3, 4), (-1, -3, 4), (1, 3, -4)]
    return n, clauses


def rank(xs):
    pivots = {}
    for x in xs:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def whole_law(body, words, block):
    k = len(words)
    assert rank([body.field.tag(w, body.t) for w in words]) == k
    rank_on = [rank([1+2*w for i, w in enumerate(words) if x >> i & 1])
               for x in range(1 << k)]
    cut = sum(1 << i for i, w in enumerate(words) if w in block)
    assert cut.bit_count() == len(block)
    q = body.q
    numerator = denominator = 0
    masses = []
    for m in range(q):
        # Lifted rank j means every word in this subset survives m independent
        # rows with probability 2^-mj. Integer inversion gives EXACT subsets.
        joint = [1 << ((k-j)*m) for j in rank_on]
        for i in range(k):
            for s in range(1 << k):
                if not s >> i & 1:
                    joint[s] -= joint[s | (1 << i)]
        assert min(joint) >= 0 and sum(joint) == 1 << (k*m)
        weight = Fraction(q-4 + (4*q if m == 0 else 0), q*q << (k*m))
        forced = [0]+[joint[s] << (k-s.bit_count()) for s in range(1, 1 << k)]
        hit = weight*sum(v for s, v in enumerate(forced) if s & cut) / 2**(k-1)
        mass = weight*sum(forced)/2**(k-1)
        masses.append((hit, mass))
        numerator += hit
        denominator += mass
    assert numerator / denominator >= Fraction(len(block), 288*k)
    return denominator, numerator / denominator


def trials(body, words, found, rng):
    first, free, depth = found
    block = [first ^ sum(v for j, v in enumerate(free) if i >> j & 1)
             for i in range(1 << len(free))]
    mass, success = whole_law(body, words, block)
    print("actual mass", mass, "score", success, float(success), "depth", depth)
    types = set()
    count = 0
    for _ in range(128):
        m = rng.randrange(7)
        rows = [rng.randrange(2 << body.names) for _ in range(body.q-1)]
        good = [x for x in words if all((r & 1) == parity((r >> 1) & x)
                                        for r in rows[:m])]
        x = affine_point(first, free, rows[:m])
        assert (x is not None) == bool(set(good) & set(block))
        if x is not None:
            assert x in good and x in block
        category = "dead" if not good else (
            "miss" if x is None else "single" if len(good) == 1 else "many")
        if category in types:
            continue
        types.add(category)
        record = first if x is None else x
        for z in [0, 1]:
            mask = 0b101001
            h = body.history(m, 4, rows, mask, z)
            correct = z ^ parity(mask & body.field.tag(record, body.t))
            for bit0, trial in enumerate(public_rows(body, None, h)):
                ok = verify(body, h, bit0, trial, body.complete(h, bit0, [record]))
                assert ok == (record in good and correct == bit0)
                count += 1
            # Exact reversible signed response on a fixed history.
            # XOR-load candidate and success, return on the fair failure coin.
            dim = 1 << (body.names+2)
            idx = np.arange(dim)
            load = idx ^ (4*record+2*int(x is not None))
            sign = np.where(idx & 2, (-1.)**correct, 1.-2*(idx & 1))
            def coin(v):
                j = idx ^ 1
                return np.where(idx & 2, v, (v[j]+(1.-2*(idx & 1))*v)/np.sqrt(2.))
            start = np.zeros(dim)
            start[0] = 1.
            end = coin(coin(start[load])*sign)[load]
            assert abs(end[0] - (0 if x is None else (-1.)**correct)) < 1.e-12
            assert abs(np.dot(end, end)-1) < 1.e-12 and np.linalg.norm(end[2:]) == 0
        if len(types) == 4:
            break
    assert len(types) == 4
    return count


def main():
    regression_check()
    n, clauses = cell()
    total = 0
    for seed in [0, 1]:
        cs = scramble(n, clauses, seed)
        a, e, core = pairs(n, cs)
        mat = adjacency(a, e)
        assert set(mat.eigenvals()) == {1, -1, sp.sqrt(5), -sp.sqrt(5)}
        words = [x for x in range(1 << n) if not any(violated(c, x) for c in cs)]
        assert len(words) == 12
        cube = 0
        for assignment in product((0, 1), repeat=len(a)):
            w = sum(q << (i-1) for i, q in zip(a, assignment))
            s = sp.Matrix([1-2*v for v in assignment])
            _, free = fiber(w, e)
            assert len(free) == sp.Rational(len(e), 2) - s.dot(mat*s)/4
            if not any(violated(c, w) for c in core):
                cube += 1 << len(free)
        assert cube == len(words)
        result = read(n, cs, 2, 8, 64, 1, 1)
        assert result[2] == 1
        body = HashBody(n, list(cs))
        total += trials(body, words, result, Random(100+seed))
        print("signed input", n, len(cs), "solutions", len(words), "activation",
              body.n, len(body.base))
    print("two signed outputs checked on complete activations", total)


if __name__ == "__main__":
    main()
