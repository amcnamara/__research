"""Binary terminal-tag normalization, inverse graph construction and finite checks."""
from itertools import combinations
from random import Random
from transversal_parity_cycles import classify, minor


def dot(x, y):
    return (x & y).bit_count() % 2


def rank(vectors):
    pivots = {}
    for w in vectors:
        while w:
            k = w.bit_length()
            if k not in pivots:
                pivots[k] = w
                break
            w ^= pivots[k]
    return len(pivots)


def col(rows, j):
    return sum((row >> j & 1) << i for i, row in enumerate(rows))


def apply(cols, mask):
    result = 0
    for j, c in enumerate(cols):
        if mask >> j & 1:
            result ^= c
    return result


def folded(A, f, g, h):
    return [r ^ (g ^ h if g >> i & 1 else 0) ^ (h if h >> i & 1 else 0)
            for i, r in enumerate(A)]


def tagged(A, f, g, h):
    n = len(A)
    D = folded(A, f, g, h)
    pivot = f.bit_length()-1
    def quotient(v):
        if v >> pivot & 1:
            v ^= f
        return (v & ((1 << pivot)-1)) | ((v >> (pivot+1)) << pivot)
    l1 = 1 << n
    l2 = 1 << (n-1)
    p0 = [quotient(1 << i) for i in range(n)] + [l1]
    p1 = [quotient(col(D, i)) ^ (l2 if (f^g^h) >> i & 1 else 0) ^
          (l1 if (f^g) >> i & 1 else 0) for i in range(n)] + [l2]
    return p0, p1


def choices(p0, p1, base):
    return [b if base >> i & 1 else a for i, (a, b) in enumerate(zip(p0, p1))]


def chart_at(p0, p1, base):
    m = len(p0)
    chosen = choices(p0, p1, base)
    assert rank(chosen) == m
    chart = {apply(chosen, z): z for z in range(1 << m)}
    others = [chart[w] for w in choices(p1, p0, base)]
    return [col(others, i) for i in range(m)]


def inverse(p0,p1):
    n = len(p0)-1
    if rank(p0[:-1]) != n-1 or rank(p0[:-1]+[p0[-1],p1[-1]]) != n+1:
        return None
    coord = {apply(p0[:-1],z):z for z in range(1 << n)}
    f = next(z for z in range(1, 1 << n) if not apply(p0[:-1], z))
    u = v = 0
    Dcols = []
    for i,d in enumerate(p1[:-1]):
        for a in range(2):
            for b in range(2):
                t = d ^ (p1[-1] if a else 0) ^ (p0[-1] if b else 0)
                if t in coord:
                    Dcols.append(coord[t])
                    u |= a << i
                    v |= b << i
    g, h = f ^ v, u ^ v
    if rank((f,g,h)) != 3:
        return None
    T = folded([col(Dcols,i) for i in range(n)],f,g,h)
    # Enumeration replaces the linear coefficient solve in this finite validator.
    for w in range(1 << n):
        A = [row ^ (w if f >> i & 1 else 0) for i,row in enumerate(T)]
        if all(row == col(A,i) and not row >> i & 1 for i,row in enumerate(A)):
            return A,f,g,h
    return None


def signatures(A,f,g,h):
    n = len(A)
    D = folded(A,f,g,h)
    return [(minor(D,s,s) ^ minor([row ^ (f^g^h if f >> i & 1 else 0)
                                   for i,row in enumerate(D)],s,s),
             minor(D,s,s) ^ minor([row ^ (f^g if f >> i & 1 else 0)
                                   for i,row in enumerate(D)],s,s))
            for s in range(1 << n)]


def integer_determinant(rows):
    # Fraction-free Gaussian elimination with row pivoting.
    a = [list(row) for row in rows]
    sign = previous = 1
    for k in range(len(a)-1):
        pivot = next((j for j in range(k, len(a)) if a[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k+1, len(a)):
            a[i][k+1:] = [(a[k][k]*x - a[i][k]*y)//previous
                           for x,y in zip(a[i][k+1:], a[k][k+1:])]
        previous = a[k][k]
    return sign*a[-1][-1]


def integer_coefficients(A, f, g, h):
    D = folded(A, f, g, h)
    n = len(A)
    result = []
    for S in range(1 << n):
        indices = [i for i in range(n) if S >> i & 1]
        body = [[D[i] >> j & 1 for j in indices] + [f >> i & 1] for i in indices]
        result.append(tuple(integer_determinant(body + [[w >> j & 1 for j in indices] + [0]])
                            for w in (f^g^h, f^g)))
    return result


def quadratic_test(p0, p1):
    m = len(p0)
    def Q(x):
        return sum(dot(x, c)*dot(x, d) for c,d in zip(p0, p1)) % 2
    polar = [sum((Q((1 << i) ^ (1 << j)) ^ Q(1 << i) ^ Q(1 << j)) << j
                 for j in range(m)) for i in range(m)]
    assert rank(polar) == 2
    assert any(Q(x) and all(not dot(x,row) for row in polar) for x in range(1 << m))


def source_checks():
    rng = Random(2362)
    charts = supports = coefficients = candidates = violations = 0
    rejected = 0
    for n, trials in ((3, 28), (4, 33), (5, 45), (6, 16)):
        for _ in range(trials):
            A = [0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2):
                    A[i] ^= 1 << j
                    A[j] ^= 1 << i
            while True:
                f, g, h = [rng.randrange(1, 1 << n) for _ in range(3)]
                if rank((f,g,h)) == 3:
                    break
            p0, p1 = tagged(A,f,g,h)
            # Change the ambient coordinates without changing any paired basis.
            rebase = [1 << i for i in range(n+1)]
            for _ in range(2*n):
                i,j = rng.sample(range(n+1), 2)
                rebase[i] ^= rebase[j]
            p0, p1 = [[apply(rebase,c) for c in cols] for cols in (p0,p1)]
            quadratic_test(p0,p1)
            recovered = inverse(p0,p1)
            assert recovered and recovered[1:] == (f,g,h)
            new0,new1 = tagged(*recovered)
            # First columns off a chosen f-pivot together with both terminals
            # determine the ambient isomorphism. Check every named column.
            idx = next(i for i in range(n) if f >> i & 1)
            old_basis = p0[:idx]+p0[idx+1:]+[p1[-1]]
            new_basis = new0[:idx]+new0[idx+1:]+[new1[-1]]
            iso = {apply(new_basis,x):apply(old_basis,x) for x in range(1 << (n+1))}
            assert [iso[c] for c in new0+new1] == p0+p1
            # A diagonal pure-square perturbation at i where e_i is not f
            # is nonzero on ker(f) and leaves terminal coordinates unchanged.
            i = next(i for i in range(n) if f != 1 << i)
            broken = p1.copy()
            broken[i] ^= p0[i]
            assert inverse(p0,broken) is None
            rejected += 1
            folded_values = signatures(A,f,g,h)
            integers = integer_coefficients(A,f,g,h)
            tagged_bases = []
            for S,(U,V) in enumerate(folded_values):
                for t,val in enumerate((U,V)):
                    full = S | (t << n)
                    assert (rank(choices(p0,p1,full)) == n+1) == val
                    if val:
                        tagged_bases.append((S,t))
                    coefficients += 1
            for z in range(1 << n):
                for a in range(2):
                    wrong = [S for S,t in tagged_bases if dot(z,S) ^ a ^ t]
                    bad_mod4 = [S for S,(u,v) in enumerate(integers)
                                if (u-v-(-1)**(a^dot(z,S))*(u+v)) % 4]
                    assert sorted(wrong) == bad_mod4
                    violations += len(wrong)
                    candidates += 1
            supports += len(tagged_bases)
            charts += 1
    return charts, supports, coefficients, candidates, violations, rejected


def embedding(B, types, k):
    m = len(B)
    u, v = types
    assert u and v and not (u & v) and (u|v) >> k & 1
    for i in range(m):
        assert not B[i] >> i & 1
        assert B[i] ^ col(B,i) == ((u if v >> i & 1 else 0) ^ (v if u >> i & 1 else 0))
    extra = 3 << m
    M = [row | (extra if (u|v) >> i & 1 else 0) for i,row in enumerate(B)]
    M.extend((1 << (m+1), 1 << m))
    p0 = [1 << i for i in range(m+2)]
    p1 = [col(M,i) for i in range(m+2)]
    p0[k],p1[k] = p1[k],p0[k]
    source = inverse(p0,p1)
    assert source
    new0,new1 = tagged(*source)
    assert chart_at(new0,new1,1 << k) == M
    feasible = [s for s in range(1 << (m+2)) if minor(M,s,s)]
    small = [s for s in range(1 << m) if minor(B,s,s)]
    assert sorted(small+[s | extra for s in small]) == feasible
    return source, M, feasible


def obstruction_checks():
    triples = (([22,21,11,4,8], 0, [42,41,32,19,8,7], False),
               ([6,21,11,4,8], 1, [44,40,33,19,8,7], True))
    for B,k,A,answer in triples:
        m = len(B)
        # Recover disjoint type classes of the alternating rank-two defect.
        types = sorted({B[i] ^ col(B,i) for i in range(m)} - {0})
        source,M,feasible = embedding(B,types,k)
        assert source == (A,7,39,23)
        mask = (1 << len(M))-1
        assert classify(M,mask) == 'even hole'
        assert all(s.bit_count() not in (1,3) for s in feasible)
        odd = [s for s in feasible if s.bit_count()%2]
        assert bool(odd) == answer
        assert not any(u and v for u,v in signatures(*source))
    radii = []
    for m in (3,5,7,9):
        B = [(1 << ((i+1)%m)) | (1 << ((i-1)%m)) for i in range(m)]
        B[0] ^= 2
        _,_,feasible = embedding(B,(1,2),0)
        radius = min(s.bit_count() for s in feasible if s.bit_count()%2)
        assert radius == m
        radii.append(radius)
    return len(triples), radii


def restrict(M, indices):
    return [sum(((M[i] >> j) & 1) << h for h,j in enumerate(indices))
            for i in indices]


def full_weight(M):
    # The polynomial algorithm uses TC-BORDER's delta-matroid intersection.
    # Here its two bordered feasibility tests are intersected by enumeration.
    n = len(M)
    t = n-1
    for i,row in enumerate(M):
        if row >> i & 1:
            return 'loop', 1 << i
    defect = [row ^ col(M,i) for i,row in enumerate(M)]
    if not any(defect):
        return 'alternating', None
    assert rank(defect) == 2
    u = next(row for row in defect if row)
    v = next(row for row in defect if row not in (0,u))
    types = [(u >> i & 1) + 2*(v >> i & 1) for i in range(n)]
    assert (1 << t) ^ col(M,t) == u | v
    C = types[t]
    assert C
    for i in range(t):
        assert (M[t] >> i & 1) == (types[i] == C)
    reach = [w | 1 << i for i,w in enumerate(M)]
    for k in range(n):
        reach = [r | reach[k] if r >> k & 1 else r for r in reach]
    comps = {tuple(j for j in range(n) if reach[i] >> j & reach[j] >> i & 1)
             for i in range(n)}
    if any(t in comp and any(types[i] not in (0,C) for i in comp) for comp in comps):
        paths = [[i] for i,c in enumerate(types) if c == C]
        visited = set(path[0] for path in paths)
        for path in paths:
            for j in range(n):
                if j in visited or not M[path[-1]] >> j & 1:
                    continue
                visited.add(j)
                extended = path+[j]
                if types[j] == 0:
                    paths.append(extended)
                else:
                    assert types[j] != C
                    length = len(path)
                    odd = extended+[t] if length%2 else extended
                    status = 'direct' if length == 1 else ('odd path' if length%2 else 'even path')
                    return status, sum(1 << k for k in odd)
        raise AssertionError('strong component has no path')
    for comp in sorted(comps):
        used = sorted(set(types[i] for i in comp)-{0})
        assert len(used) <= 2
        if len(used) < 2:
            continue
        W = restrict(M, comp)
        a,b = [sum(1 << j for j,i in enumerate(comp) if types[i] == c) for c in used]
        H = [row ^ (b if a >> j & 1 else 0) for j,row in enumerate(W)]
        assert all(row == col(H,j) and not row >> j & 1 for j,row in enumerate(H))
        m = len(comp)
        borders = [[h | (((z >> i) & 1) << m) for i,h in enumerate(H)] + [z] for z in (a,b)]
        for s in range(1 << m):
            if s.bit_count()%2 and all(minor(B,s | 1 << m,s | 1 << m) for B in borders):
                return 'border witness', sum(1 << c for i,c in enumerate(comp) if s >> i & 1)
    return 'component constant', None


def normalized_by_types(types, rng):
    n = len(types)
    t = n-1
    M = [0]*n
    for i,j in combinations(range(n),2):
        unequal = types[i] and types[j] and types[i] != types[j]
        forward = (types[i] != 0) if j == t else rng.randrange(2)
        backward = forward ^ bool(unequal)
        M[i] |= forward << j
        M[j] |= backward << i
    return M


def full_checks():
    from collections import Counter
    rng = Random(6174)
    outcomes = Counter()
    pinned = synthetic = 0
    def check(M):
        status,witness = full_weight(M)
        expected = any(minor(M,s,s) for s in range(1 << len(M)) if s.bit_count()%2)
        assert expected == (witness is not None)
        if witness is not None:
            assert witness.bit_count()%2 and minor(M,witness,witness)
        outcomes[status] += 1
    for n in range(3,8):
        for _ in range(55):
            A = [0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2):
                    A[i] |= 1 << j
                    A[j] |= 1 << i
            while True:
                f,g,h = [rng.randrange(1,1 << n) for _ in range(3)]
                if rank((f,g,h)) == 3:
                    break
            p0,p1 = tagged(A,f,g,h)
            bases = [s for s in range(1 << (n+1)) if rank(choices(p0,p1,s)) == n+1]
            for base in rng.sample(bases, min(2,len(bases))):
                M = chart_at(p0,p1,base)
                for _ in range(4):
                    free = [i for i in range(n) if rng.randrange(2)] + [n]
                    check(restrict(M,free))
                    pinned += 1
                check(M)
    for n in range(4,10):
        for _ in range(180):
            types = [1,2,3]+[rng.randrange(4) for i in range(n-4)]
            rng.shuffle(types)
            M = normalized_by_types(types+[3],rng)
            check(M)
            synthetic += 1
    # A neutral vertex in a path from the terminal type into the other classes
    # makes the even-hole example strongly connected.
    source = ([74,73,96,19,8,68,39],7,71,23)
    M = chart_at(*tagged(*source),1)
    assert M == [214,213,43,196,200,68,160,64] and classify(M,255) == 'even hole'
    check(M)
    assert full_weight(M)[0] == 'odd path'
    return pinned, synthetic, dict(sorted(outcomes.items()))


if __name__ == '__main__':
    print('charts, tagged bases, coefficient tests, candidates, mismatches, rejected perturbations')
    print(source_checks())
    print('actual even holes and odd-cycle swap radii', obstruction_checks())
    print('pinned charts, loopless type charts and full-weight outcomes', full_checks())
