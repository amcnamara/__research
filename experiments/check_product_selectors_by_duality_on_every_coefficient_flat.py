"""Truth-vector dual audit of the selector identities."""
from collections import Counter
from functools import lru_cache
from random import Random

from selecting_an_affine_product_with_cubic_coefficient_equations import ProductSections
from reading_a_quadratic_test_on_mixed_one_guard_equations import product_finder


def support(n, f):
    return sum((sum(x & t == t for t in f) % 2) << x for x in range(1 << n))


def basis(rows):
    b = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k not in b:
                b[k] = row
                break
            row ^= b[k]
    return list(b.values())


def flatmask(n, s):
    # Affine products are exactly zero and indicators of flats of codimension at most two.
    if not s:
        return True
    first = (s & -s).bit_length()-1
    d = len(basis(x ^ first for x in range(1 << n) if s >> x & 1))
    return d >= n-2 and s.bit_count() == 1 << d


def words(n, F):
    out = [0]
    for f in F:
        v = support(n, f)
        out.extend([v ^ x for x in out])
    return out


def cubic(n, m, ws):
    fn = [sum(((w >> x) & 1) << u for u, w in enumerate(ws)) for x in range(1 << n)]
    rows = set()
    for s in range(1, 1 << n):
        df = [fn[x] ^ fn[x ^ s] for x in range(1 << n)]
        values = {fn[x] & fn[x ^ s] for x in range(1 << n)}-{0}
        for t in range(n):
            a = df[0] ^ df[1 << t]
            if a:
                rows.update(a & p for p in values)
    return basis(rows)


@lru_cache(None)
def mon(m, a):
    return sum((int(u & a == a)) << u for u in range(1 << m))


def closure(m, eq, degree):
    # Intersect with RM(d-1,m) by evaluations against its dual.
    coordinates = [mon(m, 1 << i) for i in range(m)]
    dual = [mon(m, i) for i in range(1 << m) if i.bit_count() <= m-degree]

    @lru_cache(None)
    def pair(v):
        return sum(((z & v).bit_count() % 2) << j for j, z in enumerate(dual))
    U = basis(eq)
    while True:
        if (1 << (1 << m))-1 in U:
            return True
        pivots = {}
        small = []
        for v in U:
            a = pair(v)
            while a and a.bit_length() in pivots:
                b, w = pivots[a.bit_length()]
                a ^= b
                v ^= w
            if a:
                pivots[a.bit_length()] = (a, v)
            else:
                small.append(v)
        nex = basis(U+[v & c for v in small for c in coordinates])
        if len(nex) == len(U):
            return len(basis(nex+[(1 << (1 << m))-1])) == len(nex)
        U = nex


def nonempty(m):
    # Independent normal sets and all cosets. Select one canonical basis
    # by growing the orthogonal space in order of its standard echelon pivots.
    def sub(a, known):
        yield a, known
        for x in range(a, 1 << m):
            if all(not (x >> (y.bit_length()-1) & 1) for y in known):
                yield from sub(1 << x.bit_length(), known+[x])
    for _, normal in sub(1, []):
        for v in range(1 << len(normal)):
            yield [(x, v >> i & 1) for i, x in enumerate(normal)]


def audit(n, F):
    W = words(n, F)
    m = len(F)
    yes = sum(int(flatmask(n, w)) << i for i, w in enumerate(W))
    rows = cubic(n, m, W)
    find = product_finder(n, F)
    new = ProductSections(n, F)
    pins = {(a, b): sum(int((x & a).bit_count() % 2 != b) << x for x in range(1 << m))
            for a in range(1 << m) for b in (0, 1)}
    tally = Counter()
    for G in nonempty(m):
        lines = [pins[p] for p in G]
        good = yes
        for r in lines:
            good &= ~r
        for degree in (3, 4):
            assert closure(m, rows+lines, degree) != bool(good)
        assert new.feasible(G) == bool(good)
        v = find(G)
        fresh = new.find(G)
        assert bool(v) == bool(fresh) == bool(good)
        if v:
            x, (a, b) = v
            assert good >> x & 1 and support(n, a) & support(n, b) == W[x]
            y, (a, b) = fresh
            assert y == x and support(n, a) & support(n, b) == W[y]
        tally[bool(good)] += 1
    assert new.find([(0, 1)]) is None and find([(0, 1)]) is None
    print(n, m, 'selectors', yes.bit_count(), 'rows', len(rows), 'sections', tally, flush=True)
    return yes


def mixed(n, F, seed):
    # Invertible affine primary chart, followed by invertible output mixing.
    rand = Random(seed)
    A = [{1 << i} for i in range(n)]
    for _ in range(40):
        i, j = rand.sample(range(n), 2)
        A[i] ^= A[j]
        if rand.randrange(2):
            A[i] ^= {0}
    out = []
    for row in F:
        v = set()
        for t in row:
            w = {0}
            for i, a in enumerate(A):
                if t >> i & 1:
                    mult = Counter(s | u for s in w for u in a)
                    w = {z for z in mult if mult[z] % 2}
            v ^= w
        out.append(v)
    for _ in range(40):
        i, j = rand.sample(range(len(F)), 2)
        out[i] ^= out[j]
    return out


def external():
    # Outside the presentation. A 3 by 3 grid of products and an inhomogeneous
    # affine coefficient slice encoding multiplication on two variables.
    F = [{(1 << i) | (1 << (j+3))} for i in range(3) for j in range(3)]
    pins = [(1, 1), (2 | 8, 0), (4 | 64, 0), (2 | 16, 0), (4 | 256, 0)]
    good = ProductSections(6, F)
    ref = product_finder(6, F)
    grid = words(6, F)
    cases = Counter()
    for x in range(8):
        G = pins+[(a, x >> i & 1) for i, a in enumerate((2, 4, 32))]
        true = [i for i, w in enumerate(grid) if flatmask(
            6, w) and all((a & i).bit_count() % 2 == b for a, b in G)]
        assert len(true) == int(((x & 3) == 3) == (x >> 2))
        for hit in (good.find(G), ref(G)):
            assert bool(hit) == bool(true)
            if hit:
                assert hit[0] == true[0]
        cases[bool(true)] += 1
    print("outside grid", cases)


if __name__ == '__main__':
    assert audit(2, [{3}, {2}, {1}]) == 127
    assert len(basis(mon(3, i) for i in range(7))) == 7
    assert all(mon(3, i).bit_count() % 2 == 0 for i in range(7))
    audit(4, [{3, 5, 9}, {6, 10}, {12}, {3, 1, 2}, {1, 2, 5, 9}])
    # The original five- and six-variable deletion controls from 0321.
    audit(5, [{3, 5, 17}, {2, 18}, {4, 12, 20}, {24}, {8, 9, 12}])
    audit(6, [{9, 3, 33}, {2, 34}, {4, 12, 36}, {8, 24, 40}, {48}, {17, 16, 24}])

    F = mixed(4, [{3, 5, 9}, {6, 10}, {12}, {3, 1, 2}, {1, 2, 5, 9}], 1410)
    yes = audit(4, F)
    assert yes.bit_count() == 12
    assert [x for x in range(32) if yes >> x & 1 and x & 8] == [9, 25]
    witness = ProductSections(4, F).find([(8, 1)])
    assert witness[0] == 9
    print("mixed", F, "fourth coefficient one", witness)
    external()
