"""Finite independent checks for RC-GRAPH, RC-SWITCH and RC-PROBE."""

from itertools import combinations
from random import Random


def rank(items):
    pivots = {}
    for t in items:
        while t:
            i = t.bit_length()-1
            if i not in pivots:
                pivots[i] = t
                break
            t ^= pivots[i]
    return len(pivots)


def dot(x, y):
    return (x & y).bit_count() % 2


def graph_family(l, oriented):
    right = list(combinations(range(l), 2))
    for k in range(0, l-4, 5):
        for s in (3, 4, 5):
            right.extend(combinations(range(k, k+5), s))
    m = l + len(right)
    A = [0]*m
    for j, t in enumerate(right, l):
        for i in t:
            A[i] |= 1 << j
            A[j] |= 1 << i
    if oriented:
        for i in range(0, l-2, 3):
            for u, v in [(i, i+1), (i+1, i+2), (i+2, i)]:
                A[u] |= 1 << v
    return A, right


def even_dual(x, m):
    return x ^ ((1 << m)-1) if x >> (m-1) & 1 else x


def planes(A):
    m = len(A)
    return [(even_dual(1 << i, m), even_dual(row, m)) for i, row in enumerate(A)]


def unsplit(P):
    m = len(P)
    for subset in range(1, 1 << m):
        actual = rank(v for i, pair in enumerate(P) if subset >> i & 1 for v in pair)
        if actual < min(m-1, subset.bit_count()+1):
            return False
    return True


def polar(P, n):
    matrix = [0]*n
    for a, b in P:
        for i in range(n):
            matrix[i] ^= (b if a >> i & 1 else 0) ^ (a if b >> i & 1 else 0)
    return rank(matrix)


def family_checks(rng):
    minor_checks = subproblems = 0
    for l in (10, 11, 15, 20):
        for oriented in (False, True):
            A, right = graph_family(l, oriented)
            m = len(A)
            P = planes(A)
            lines = [{a, b, a^b} for a, b in P]
            assert sum(map(len, lines)) == len(set.union(*lines)) == 3*m
            assert polar(P, m-1) == (2*(l//3) if oriented else 0)
            blocks = []
            for k in range(0, l-4, 5):
                B = set(range(k, k+5))
                ids = B | {l+j for j, t in enumerate(right) if set(t) <= B}
                assert set(range(1, 32)) == {x >> k for x in set.union(*(lines[i] for i in ids))
                                             if x and not (x & ~(31 << k))}
                blocks.append(ids)
            assert sum(map(len, blocks)) == len(set.union(*blocks))
            for _ in range(50):
                deleted = set(rng.sample(range(m), len(blocks)-1))
                live = set.union(*(line for i, line in enumerate(lines) if i not in deleted))
                assert any(not (ids & deleted) for ids in blocks)
                assert len(live)-rank(live) >= 2*m+1-3*len(deleted)
                minor_checks += 1
            s = 1
            t = sum((dot(row, s)^1) << i for i, row in enumerate(A))
            for _ in range(60):
                x = rng.getrandbits(m-1)
                x |= (x.bit_count() % 2) << (m-1)
                axs = sum(dot(row, x) << i for i, row in enumerate(A))
                hits = ((x^s) & (axs^t)).bit_count()
                if not oriented:
                    assert hits % 2
                else:
                    assert all(dot(A[i], 7) for i in range(3))
                subproblems += 1
    for l in (3, 4):
        for oriented in (False, True):
            A, _ = graph_family(l, oriented)
            assert unsplit(planes(A))
    return minor_checks, subproblems


def exact(A, f, g):
    m = len(A)
    for x in range(1 << m):
        if not x.bit_count() % 2 and all(((x^f) >> i & 1) or (dot(row, x) ^ (g >> i & 1))
                                       for i, row in enumerate(A)):
            return True
    return False


def switch(A, f, g):
    m = len(A)
    z = f ^ ((1 << m)-1)
    if not z.bit_count() % 2:
        return True
    if any(dot(row, z) != (g >> i & 1) for i, row in enumerate(A)):
        return True
    return any(s.bit_count() % 2 and all(dot(A[i], s) for i in range(m) if s >> i & 1)
               for s in range(1 << m))


def switch_checks(rng):
    tests = 0
    for m in (3, 4, 5, 6):
        for _ in range(25):
            A = [rng.randrange(1 << m) & ~(1 << i) for i in range(m)]
            offsets = [(rng.randrange(1 << m), rng.randrange(1 << m)) for _ in range(30)]
            for z in range(1 << m):
                if z.bit_count() % 2:
                    f = z ^ ((1 << m)-1)
                    g = sum(dot(row, z) << i for i, row in enumerate(A))
                    offsets.append((f, g))
            for f, g in offsets:
                assert switch(A, f, g) == exact(A, f, g)
                tests += 1
    return tests


def probe_checks(rng):
    count = [0, 0, 0, 0]
    for m in (5, 6):
        n = m-1
        full_table = (1 << (1 << n))-1
        slices = [(t, full_table^t) for a in range(1, 1 << n)
                  for t in [sum(dot(a, x) << x for x in range(1 << n))]]
        programs = [[1 << ((i+1) % m) for i in range(m)]]
        programs += [[rng.randrange(1 << m) & ~(1 << i) for i in range(m)] for _ in range(250)]
        for A in programs:
            P = planes(A)
            if not unsplit(P):
                continue
            omega = polar(P, n)
            z = 1
            exceptional = (((1 << m)-1)^z,
                           sum(dot(row, z) << i for i, row in enumerate(A)))
            for f, g in [exceptional, (rng.randrange(1 << m), rng.randrange(1 << m))]:
                h = [sum((int(dot(a, x) == (f >> i & 1) and dot(b, x) == (g >> i & 1))) << x
                         for x in range(1 << n)) for i, (a, b) in enumerate(P)]
                all_scopes = [0]
                for t in h:
                    all_scopes += [s^t for s in all_scopes]
                large_scopes = {all_scopes[-1]} | {all_scopes[-1]^t for t in h}
                probe = any(any(s & x == x for s in all_scopes) and
                            any(s & y == y for s in all_scopes) for x, y in slices)
                detected = any(any(s & x == x for s in large_scopes) and
                               any(s & y == y for s in large_scopes) for x, y in slices)
                assert probe == detected
                assert not probe or not exact(A, f, g)
                assert omega <= 2 or not probe
                if omega >= 4:
                    assert all_scopes[0] == 0 and not any(t in (0, full_table) for t in all_scopes[1:])
                count[0] += 1
                count[1] += probe
                count[2] += omega >= 4
                count[3] += omega >= 4 and not exact(A, f, g)
    return count


def mod_checks(rng):
    # Compare bounded-ball witnesses with the full cube, and independently check
    # the fixed-modulus Boolean degrees by a complete subset Möbius transform.
    tests = 0
    for n in (5, 7, 8):
        for _ in range(40):
            holes = [(rng.randrange(1 << n), rng.randrange(1 << n), rng.randrange(2),
                      rng.randrange(2), rng.randint(-6, 7)) for _ in range(n+2)]
            values = [sum(c for a, b, f, g, c in holes
                          if dot(a, y) == f and dot(b, y) == g) for y in range(1 << n)]
            for M in (2, 4):
                D = 2*(M-1)
                center = rng.randrange(1 << n)
                valid = [int(v % M == 0) for v in values]
                assert any(valid) == any(v for y, v in enumerate(valid)
                                         if (y^center).bit_count() <= D)
                coeff = valid[:]
                for i in range(n):
                    for y in range(1 << n):
                        if y >> i & 1:
                            coeff[y] ^= coeff[y ^ (1 << i)]
                assert all(y.bit_count() <= D for y, c in enumerate(coeff) if c)
                tests += 1
    A = [1 << ((i+1)%6) for i in range(6)]
    P = planes(A)
    assert unsplit(P) and polar(P, 5) == 4
    counts = {sum(1 for i in range(6) if s >> i & 1 and not dot(A[i], s))
              for s in range(64) if s.bit_count() % 2}
    assert counts == {1, 2, 3}
    return tests


def sparse_right(t):
    l = t*t
    pairs = {tuple(sorted((i, (i+1) % l))) for i in range(l)}
    for i in range(t):
        for j in range(t):
            u = i*t+j
            others = [((i+2*j) % t, j), ((i+2*j+1) % t, j),
                      (i, (j+2*i) % t), (i, (j+2*i+1) % t)]
            for a, b in others:
                v = a*t+b
                if u != v:
                    pairs.add(tuple(sorted((u, v))))
    right = set(pairs)
    for first in range(0, l-5, 6):
        for size in range(2, 7):
            right.update(combinations(range(first, first+6), size))
    return sorted(right), pairs


def join_cycle(base, r, selector):
    offset = len(base)
    A = list(base) + [0]*r
    cycle_mask = ((1 << r)-1) << offset
    for i in range(offset):
        if selector >> i & 1:
            A[i] |= cycle_mask ^ (1 << (offset+1))
    for j in range(r):
        A[offset+j] = 1 << (offset+(j+1) % r)
    A[offset] |= selector
    return A


def ring_checks():
    subgraphs = modules = 0
    for l, r in [(3, 4), (3, 6), (4, 4), (3, 8)]:
        base, _ = graph_family(l, False)
        for selector in [1, 3]:
            A = join_cycle(base, r, selector)
            m = len(A)
            assert polar(planes(A), m-1) >= r-4
            full = (1 << m)-1
            for s in range(1 << m):
                if s.bit_count() % 2:
                    assert any(s >> i & 1 and not dot(row, s) for i, row in enumerate(A))
                    subgraphs += 1
                if 2 <= s.bit_count() < m:
                    assert any((full^s) >> i & 1 and row & s not in (0, s)
                               for i, row in enumerate(A))
                    modules += 1
    return subgraphs, modules


def pin_checks(rng, joined=False):
    reports = points = 0
    l = 49
    right, edges = sparse_right(7)
    m = l+len(right)
    # An arbitrary asymmetric modification on left coordinates.
    A = [rng.getrandbits(l) & ~(1 << i) if i < l else 0 for i in range(m)]
    for j, t in enumerate(right, l):
        for i in t:
            A[i] |= 1 << j
            A[j] |= 1 << i
    P = planes(A)
    freq = [q for a,b in P for q in [a,b,a^b]]
    assert len(set(freq)) == 3*m
    left = (1 << l)-1

    def clean(word, basis):
        for b in basis:
            if word >> (b.bit_length()-1) & 1:
                word ^= b
        return word

    def basis(words):
        piv = []
        for w in words:
            v = clean(w, piv)
            if v:
                piv.append(v)
                piv.sort(reverse=True)
        return piv

    for _ in range(45):
        probes = [rng.choice([rng.choice(freq), rng.getrandbits(l), rng.getrandbits(m-1)])
                  for _ in range(rng.randint(1, 3))]
        K = basis(probes)
        vectors = [0]
        for g in K:
            vectors.extend([z^g for z in vectors])
        KW = basis(v for v in vectors if not (v & ~left))
        marked = {v.bit_length()-1 for v in KW}
        for v in KW:
            assert 0 <= v < 1 << l
        for v in vectors:
            if not v & ~left and v.bit_count() <= 12:
                marked.update(i for i in range(l) if v >> i & 1)
        good = set(range(l))

        def remove(i):
            first = i//6*6
            good.difference_update(range(first, first+6) if first+6 <= l else [i])

        for i in marked:
            remove(i)
        counts, representatives = {}, {}
        for q in freq:
            r = clean(q, K)
            counts[r] = counts.get(r, 0)+1
            representatives[q] = r
        deleted = set(rng.sample(range(m), rng.randrange(3)))
        protected = {sum(1 << i for i in t): t for t in right
                     if len(t) % 2 == 0 and all(i in good for i in t)}
        for q, t in protected.items():
            idx = right.index(t)+l
            if counts[representatives[q]] != 1 or idx in deleted:
                remove(t[0])
        assert l-len(good) <= (126 if joined else 102)*len(K)+6*len(deleted)
        assert rank(clean(1 << i, K) for i in good) == len(good)
        values = {}
        signs = [rng.getrandbits(2) for i in range(m)]
        phase = rng.getrandbits(m-1)
        for i,(a,b) in enumerate(P):
            if i not in deleted:
                for q,offset in [(a,signs[i]&1),(b,signs[i]>>1),(a^b,signs[i].bit_count()%2)]:
                    r = clean(q, K)
                    values[r] = values.get(r,0) + (-1 if offset ^ dot(q, phase) else 1)
        for q,t in protected.items():
            if all(i in good for i in t):
                assert values[clean(q,K)] != 0
                points += 1
        reports += 1
    return reports, points


def ring_probe_supports(rng):
    base,_ = graph_family(3, False)
    r = 48
    A = join_cycle(base,r,1)
    start = len(base)
    z = 1
    corrected = 0
    for _ in range(50):
        pool = list(range(0, r, 3))
        queries, answers, equations = [], [], []
        for j in range(3):
            query = rng.getrandbits(len(A))
            # Keep homogeneous support equations in cycle coordinates.
            pred = lambda i: int(bool(query & (1 << (start+(i-1)%r))))
            b = int(sum(pred(i) for i in pool) > len(pool)/2)
            pool = [i for i in pool if pred(i) == b]
            equations.append(sum((((query >> (start+i)) & 1) ^ b) << i for i in range(r)))
            queries.append(query)
            answers.append(dot(z, query)^b)
        for subset in range(1, 1 << len(pool)):
            terms = [i for j, i in enumerate(pool) if subset >> j & 1]
            T = sum(1 << i for i in terms)
            if any(dot(T, eq) for eq in equations):
                continue
            S = T if len(terms) % 2 else T | (1 << ((terms[0]-1)%r))
            switch = S << start
            assert switch.bit_count() % 2
            x = z ^ switch
            assert [dot(x, q) for q in queries] == answers
            violations = sum(1 << i for i,row in enumerate(A)
                             if switch >> i & 1 and not dot(row, switch))
            assert violations == T << start
            corrected += 1
    assert corrected
    return corrected


if __name__ == '__main__':
    rng = Random(731920)
    print('punctured profiles, graph samples:', *family_checks(rng))
    print('chart decisions:', switch_checks(rng))
    print('probe profiles, certificates, high rank, high-rank rejects:', *probe_checks(rng))
    print('modular ball and ANF degree checks:', mod_checks(rng))
    print('pinned sparse charts and surviving frequencies:', *pin_checks(rng))
    print('joined ring odd sets and candidate modules:', *ring_checks())
    print('pinned rejecting rings and surviving frequencies:', *pin_checks(rng, joined=True))
    print('adaptive transcript exact violation supports:', ring_probe_supports(rng))
