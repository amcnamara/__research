"""Finite checks of projective-line descent and the four-terminal spread obstruction."""

from itertools import combinations, product
from random import Random

from quaternary_descent import augment, scaled_pair
from terminal_pfaffian_minors import bits, mul, pfaffian


def wedge(u, v):
    return [[mul(a, d) ^ mul(b, c) for c, d in zip(u, v)] for a, b in zip(u, v)]


def plus(a, b):
    return [[x^y for x,y in zip(row,other)] for row,other in zip(a,b)]


def scale(a, d):
    return [[mul(x, mul(d[i], d[j])) for j,x in enumerate(row)] for i,row in enumerate(a)]


def image_lines(delta):
    n = len(delta)
    cols = [tuple(row) for row in delta if any(row)]
    if not cols:
        return []
    u = cols[0]
    span = {tuple(mul(t,x) for x in u) for t in range(4)}
    v = next(col for col in cols if col not in span)
    return [list(u)] + [[mul(t,x)^y for x,y in zip(u,v)] for t in range(4)]


def solve3(eq, n):
    rows = [[c % 3 for c in row] for row in eq]
    pivots = []
    for col in range(n):
        j = next((j for j in range(len(pivots),len(rows)) if rows[j][col]), None)
        if j is None:
            continue
        i = len(pivots)
        rows[j], rows[i] = rows[i], rows[j]
        rows[i] = [c*rows[i][col] % 3 for c in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[col]:
                rows[j] = [(x-row[col]*y)%3 for x,y in zip(row,rows[i])]
        pivots.append(col)
    if any(row[-1] and not any(row[:-1]) for row in rows):
        return None
    sol = [0]*n
    for i,p in enumerate(pivots):
        sol[p] = rows[i][-1]
    return sol


def recognize(a, delta):
    n = len(a)
    base = []
    for i, j in combinations(range(n), 2):
        if a[i][j]:
            row = [0]*(n+2)
            row[i] = row[j] = 1
            row[-1] = 1-a[i][j]
            base.append(row)
    for w in image_lines(delta):
        eq = base.copy()
        for i, val in enumerate(w):
            if val:
                row = [0]*(n+2)
                row[i], row[n], row[-1] = 1, -1, 1-val
                eq.append(row)
        ans = solve3(eq, n+1)
        if ans is not None:
            return [1+p for p in ans[:-1]], [int(x!=0) for x in w]
    return None


def check_id(a, delta, answer):
    d, u = answer
    n = len(a)
    base = scale(a, d)
    assert all(x < 2 for row in base for x in row)
    upd = scale(delta, d)
    v = upd[u.index(1)]
    assert wedge(u,v) == upd
    f0, f1 = pfaffian(base), pfaffian(plus(base,upd))
    pfs = []
    for b in ([x&1 for x in v], [x>>1 for x in v]):
        pfs.append((pfaffian(augment(base,u,b)), pfaffian(plus(base, wedge(u,b)))))
    discrepancy = set()
    for s in range(1 << n):
        border = s | (3 << n)
        found = any(f(border) and g(s) for f,g in pfs)
        direct = bool(f1(s) and not f0(s))
        assert found == direct
        if direct:
            discrepancy.add(s)
    return discrepancy


def check_lines(rng):
    counts = [0,0,0]
    for _ in range(95):
        n = rng.randint(3,6)
        z = [[0]*n for i in range(n)]
        for i,j in combinations(range(n),2):
            z[i][j] = z[j][i] = rng.randrange(2)
        gauge = [rng.randint(1,3) for i in range(n)]
        a = scale(z, gauge)
        u = [rng.randrange(2 if counts[0]%2 else 4) for i in range(n)]
        v = [rng.randrange(4) for i in range(n)]
        delta = scale(wedge(u,v), gauge)
        if not any(any(row) for row in delta):
            continue
        answer = recognize(a,delta)
        ls = image_lines(delta)
        brute = any(all(mul(c,mul(d[i],d[j])) < 2 for i,row in enumerate(a)
                        for j,c in enumerate(row) if i<j and c)
                    and any(len({mul(x,y) for x,y in zip(w,d) if x}) == 1 for w in ls)
                    for d in product((1,2,3), repeat=n))
        assert bool(answer) == brute
        counts[0] += 1
        if answer:
            counts[1] += 1
            check_id(a,delta,answer)
            counts[2] += 1 << n

    a = [[0]*4 for i in range(4)]
    for i,j in [(0,1),(1,2),(2,3),(0,3),(0,2)]:
        a[i][j] = a[j][i] = 1
    delta = wedge([1,0,0,0], [0,1,2,0])
    assert scaled_pair([a, plus(a,delta)]) is None
    assert check_id(a, delta, recognize(a,delta)) == {15}

    a = [[0,1,0,0],[1,0,3,1],[0,3,0,2],[0,1,2,0]]
    delta = wedge([1,0,0,1], [0,1,2,1])
    assert scaled_pair([a, plus(a,delta)]) is None
    assert check_id(a, delta, recognize(a,delta))
    return counts


def terminal_pair(graph, labels, factor=1):
    n = len(labels)
    p, q, r = ([x >> b & 1 for x in labels] for b in range(3))
    w = [mul(factor, y ^ (z << 1)) for y, z in zip(q, r)]
    k = plus(graph, [[mul(2, val) for val in row] for row in wedge(q,r)])
    base = [row + [w[i]] for i,row in enumerate(k)] + [w + [0]]
    return base, wedge(p+[1], w+[1])


def check_rotation():
    k3 = [[int(i!=j) for j in range(3)] for i in range(3)]
    a, delta = terminal_pair(k3, [4,5,3])
    assert scaled_pair([a]) == [1,1,2,3] and recognize(a,delta) is None
    a, delta = terminal_pair(k3, [4,5,3], 3)
    assert check_id(a,delta,recognize(a,delta)) == set()

    compared = outside = positive = only_swapped = 0
    for edges in range(8):
        g = [[0]*3 for _ in range(3)]
        for bit, (i,j) in enumerate(combinations(range(3),2)):
            g[i][j] = g[j][i] = edges >> bit & 1
        for labels in product(range(1,8), repeat=3):
            if len(set(labels)) < 3 or labels[0] ^ labels[1] ^ labels[2] == 0:
                continue
            a, delta = terminal_pair(g,labels)
            descent = scaled_pair([a])
            swapped = [(x&1) | ((x&2)<<1) | ((x&4)>>1) for x in labels]
            alt, _ = terminal_pair(g, swapped)
            if descent is None:
                only_swapped += scaled_pair([alt]) is not None
                continue
            assert len({x>>1 for x in labels if x>>1}) <= 2
            outside += recognize(a,delta) is None
            new, upd = terminal_pair(g,labels,descent[-1])
            ans = recognize(new,upd)
            assert ans is not None
            found = check_id(new,upd,ans)
            p0,p1 = pfaffian(a),pfaffian(plus(a,delta))
            assert found == {s for s in range(16) if p1(s) and not p0(s)}
            valid = set()
            for s in range(8):
                sig = 0
                for v in bits(s):
                    sig ^= labels[v]
                if sig == 1 and all(sum(g[i][j] for j in bits(s)) % 2 == 0 for i in bits(s)):
                    valid.add(s)
            assert bool(found) == bool(valid)
            assert all(any((s & mask) == s for s in valid) for mask in found)
            compared += 1
            positive += bool(found)
    return compared, outside, positive, only_swapped


def pivot_via_pf(a, u):
    f = pfaffian(a)
    n = len(a)
    unit = f(u)
    assert unit
    inverse = mul(unit,unit)
    return [[0 if i==j else mul(inverse,f(u ^ (1<<i) ^ (1<<j)))
             for j in range(n)] for i in range(n)]


def hom_chart(a, q, r, lam, eta):
    core = plus(a,[[mul(lam,x) for x in row] for row in wedge(q,r)])
    w = [y ^ mul(eta,z) for y,z in zip(q,r)]
    return [row + [w[i]] for i,row in enumerate(core)] + [w+[0]]


def check_source_pivots():
    rng = Random(44185)
    checked = flipped = 0
    for _ in range(45):
        n = rng.randrange(3,7)
        a = [[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            a[i][j] = a[j][i] = rng.randrange(2)
        q,r = ([rng.randrange(2) for _ in range(n)] for _ in range(2))
        h = augment(a,q,r)
        f = pfaffian(a)
        charts = {(l,e):hom_chart(a,q,r,l,e) for l,e in product((2,3),repeat=2)}
        for u in range(1<<n):
            if not f(u):
                continue
            hp = pivot_via_pf(h,u)
            ap = [row[:n] for row in hp[:n]]
            qp,rp = hp[-2][:n],hp[-1][:n]
            beta = hp[-2][-1]
            for (l,e),old in charts.items():
                L = 1 ^ mul(l,beta)
                invL = mul(L,L)
                ref = scale(pivot_via_pf(charts[mul(l,invL),e],u),[1]*n+[invL])
                assert ref == hom_chart(ap,qp,rp,l,e)
                checked += 1
                flipped += beta
    return checked,flipped


def eisenstein_moments():
    def norm(z):
        r,s = z
        return r*r-r*s+s*s
    def rot(z):
        r,s = z
        return -s, r-s
    count = 0
    for x,y,u,v in product(range(-3,4), repeat=4):
        a,b = (x,y),(u,v)
        factors = [(0,0),b,rot(b),rot(rot(b))]
        vals = [norm((x+i,y+j)) for i,j in factors] + [norm(b)]
        na,nb = norm(a), norm(b)
        assert sum(vals) == 4*(na+nb)
        assert sum(i*i for i in vals) == 4*(na*na+nb*nb+3*na*nb)
        assert all(z*z % 8 == (z % 2) for z in vals)
        count += 1
    return count


PAIRS = list(combinations(range(4),2))


def Q(x):
    return sum((x>>i&1)*(x>>(5-i)&1) for i in range(3)) % 2


def dot(x,y):
    return (x&y).bit_count() % 2


def spread():
    forms = [(a,p,b) for a,p,b in product(range(2),range(64),range(2))
             if a*b == Q(p)]
    def value(form, a, B, q):
        c,p,b = form
        return c*a ^ dot(p,B) ^ b*q
    den1 = [sum(value(f,1,B,Q(B)) << B for B in range(64)) for f in forms]
    bad = []
    for v in [(1,0),(0,1),(1,1),(1,2),(1,3)]:
        r = v[0] | v[1]<<2
        s = mul(2,v[0]) | mul(2,v[1])<<2
        B = sum((((r>>i&1)*(s>>j&1)) ^ ((s>>i&1)*(r>>j&1))) << h
                for h,(i,j) in enumerate(PAIRS))
        bad.append(B)
    nontrivial = 0
    for i,f in enumerate(forms):
        for j,g in enumerate(forms[i:],i):
            if den1[i] & den1[j] or f == (0,0,0) or g == (0,0,0):
                continue
            assert f[0]^g[0] == 1 and f[1:] == g[1:] and f[2] == 0
            if f[1]:
                assert sum(value(f,0,B,0) & value(g,0,B,0) for B in bad) >= 2
                nontrivial += 1
    return len(forms), nontrivial


if __name__ == '__main__':
    print('scalings checked, recognized, principal-support comparisons:', *check_lines(Random(855122)))
    print('descended TP triples, outside raw line, yes, extra swapped:', *check_rotation())
    print('source pivot chart transforms, nontrivial swaps:', *check_source_pivots())
    print('Eisenstein lift comparisons:', eisenstein_moments())
    print('pure probes, nontrivial denominator-disjoint pairs:', *spread())
