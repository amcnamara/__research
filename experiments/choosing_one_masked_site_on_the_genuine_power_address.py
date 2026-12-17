"""Encode a proper ternary source so every name has a fresh affine mask.

The decoder can prescribe one effective measurement row before printing.
Raw literals use names 1..N.  Words are packed from bit zero.  An affine
row has its constant at bit zero and acts on 2*x+1.  No truth or restricted
answer is an input to reprint(), impose(), or signed_score().
"""
from itertools import combinations, product

START = (1, 2, 1)  # offset row for each accumulator, zero based


def bit(x, literal):
    return ((x >> (abs(literal) - 1)) & 1) ^ (literal < 0)


def parity(x):
    return x.bit_count() & 1


def value(q, x):
    return parity(q & (2*x + 1))


def valid(F, x):
    return all(any(bit(x, lit) for lit in c) for c in F)


def arity(n, m):
    return 6 + 4*n + m


def indices(n, m, a):
    lo = 4 + n + m + a*(n + 1)
    return range(lo, lo + n + 1)


def reprint(n, F, rows):
    """m = len(F) clauses. Three masks r,s,t then masked payload, ORs, chains."""
    assert n >= 3 and len(rows) == 3 and all(0 <= q < 2 << n for q in rows)
    out = []

    def xor(a, b, c):
        # Each forbidden odd corner. Signed inputs are allowed.
        out.extend((u*a, v*b, -u*v*c) for u, v in product((1,-1), repeat=2))

    def copy(a, b):
        pad = next(i for i in (1,2,3) if i not in (a, b))
        out.extend((u*a, -u*b, v*pad) for u, v in product((1,-1), repeat=2))

    def masked(lit):
        assert 1 <= abs(lit) <= n
        return lit + (3 if lit > 0 else -3)

    for z, clause in enumerate(F, 4 + n):
        a, b, c = map(masked, clause)
        assert len({abs(a),abs(b),abs(c)}) == 3
        # z is majority(a,b,not r). Require NAE(z,c,r).
        for u, v in combinations((a, b, -1), 2):
            out.extend([(-u, -v, z), (u, v, -z)])
        out.extend([(z, c, 1), (-z, -c, -1)])

    for a, q in enumerate(rows):
        current = offset = START[a] + 1
        for j, z in enumerate(indices(n, len(F), a)):
            col = j + 4 if j < n else 1
            used = q >> (j + 1) & 1 if j < n else parity(q >> 1)
            if used:
                xor(current, col, z)
            else:
                copy(current, z)
            current = z
        xor(current, offset, -(a+1) if q & 1 else a+1)
    N = arity(n, len(F))
    assert len(out) == 8*len(F) + 12*(n + 2)
    assert all(len(set(map(abs, row))) == 3 and
               all(1 <= abs(v) <= N for v in row) for row in out)
    return N, tuple(out)


def bake(n, F, rows, x):
    """Generator-side witness. Also defined for old words that fail."""
    r, s, t = (value(q, x) for q in rows)
    w = r + 2*s + 4*t + ((x ^ ((1 << n) - 1 if r else 0)) << 3)
    for z, (a, b, _) in enumerate(F, 4 + n):
        w |= ((bit(x, a) | bit(x, b)) ^ r) << (z - 1)
    for a, q in enumerate(rows):
        u = bit(w, START[a] + 1)
        for j, z in enumerate(indices(n, len(F), a)):
            if j < n:
                u ^= (q >> (j+1) & 1) & bit(w, 4+j)
            else:
                u ^= parity(q >> 1) & r
            w |= u << (z - 1)
    return w


def locate(n, m, rows, i):
    """Site i's multiplier row is rows[p] XOR extra, with extra independent
    of rows[p]. The remaining sign (payload or first-two OR) is fixed.
    """
    assert 1 <= i <= arity(n, m)
    if i <= 3:
        return i-1, 0
    if i < 4 + n + m:
        return 0, 0
    a, j = divmod(i - (4+n+m), n+1)
    terms = rows[a] & ((2 << min(j+1, n)) - 2)
    swap = j < n and parity(terms)
    return START[a], terms ^ (rows[0] if swap else 0)


def impose(n, m, coins, i, q):
    """Draw coins as three uniform rows. Overwrite a single row to make
    name i carry the designated row q. The other two draws are retained.
    """
    p, extra = locate(n, m, coins, i)
    return tuple((q ^ extra) if j == p else u for j, u in enumerate(coins))


def signed_score(n, F, i, coins, q, z, chooser):
    """z is a proposed first root bit. The original formula F and the
    row q are public to the reduction. Chooser gets only the reprint.
    For a bounded call unrelated outputs receive zero.
    """
    rows = impose(n, len(F), coins, i, q)
    N, G = reprint(n, F, rows)
    result = chooser(N, G)
    if result not in ((i, 0), (i, 1)):
        return 0
    return (-1)**(z ^ result[1])
