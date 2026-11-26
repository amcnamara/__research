"""Finite checks for the compulsory terminal and the quaternary rank-two updates."""

from functools import lru_cache
from random import Random


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def mul(x, y):
    z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return z ^ (7 if z & 4 else 0)


def pfaffian(a):
    @lru_cache(None)
    def visit(mask):
        if not mask:
            return 1
        i = (mask & -mask).bit_length()-1
        left = mask ^ (1 << i)
        value = 0
        for j in bits(left):
            value ^= mul(a[i][j], visit(left ^ (1 << j)))
        return value
    return visit


def det2(a, mask):
    ids = list(bits(mask))
    rows = [sum(a[i][j] << k for k, j in enumerate(ids)) for i in ids]
    pivots = {}
    for y in rows:
        while y:
            p = y.bit_length()-1
            if p not in pivots:
                pivots[p] = y
                break
            y ^= pivots[p]
    return int(len(pivots) == len(ids))


def check(a, p, probes=3, exchange_example=False):
    n = len(a)
    size = n + probes
    h = [[a[i][j] if i < n and j < n else
          p[i] >> (j-n) & 1 if i < n else
          p[j] >> (i-n) & 1 if j < n else 0
          for j in range(size)] for i in range(size)]
    pf = pfaffian(h)
    c0 = [[0]*(n+1) for _ in range(n+1)]
    c1 = [[0]*(n+1) for _ in range(n+1)]
    actual_solver = border_solver = False
    checks = 0
    if probes == 3:
        x, y, z = ([w >> i & 1 for w in p] for i in range(3))
        mixed = [b ^ (c << 1) for b,c in zip(y,z)]
        for i in range(n):
            c0[i][n] = c0[n][i] = mixed[i]
            c1[i][n] = c1[n][i] = x[i]
            for j in range(n):
                c0[i][j] = a[i][j] ^ (2*((y[i]*z[j]) ^ (y[j]*z[i])))
                c1[i][j] = c0[i][j] ^ (x[i]*mixed[j]) ^ (mixed[i]*x[j])
        pf0, pf1 = pfaffian(c0), pfaffian(c1)
        def lift(c, right, other):
            return [[(c[i][j] & 1) ^ (right[i] & right[j]) ^
                     (right[i] & other[j]) ^ (other[i] & other[j])
                     for j in range(n+1)] for i in range(n+1)]
        bin0 = lift(c0,y+[1],z+[0])
        bin1 = lift(c1,[u^v for u,v in zip(x,y)]+[0],z+[0])
        for i in range(n+1):
            for j in range(n+1):
                u,v = x+[1],mixed+[1]
                assert c0[i][j] ^ c1[i][j] == mul(u[i],v[j]) ^ mul(u[j],v[i])
        f,g,h0 = x+[1],y+[1],z+[0]
        pencil = []
        for t in range(4):
            low, high = t & 1, t >> 1
            c = [[c0[i][j] ^ mul(t, c0[i][j] ^ c1[i][j]) for j in range(n+1)]
                 for i in range(n+1)]
            u = [g[i] ^ ((low^high) & f[i]) for i in range(n+1)]
            v = [h0[i] ^ (high & f[i]) for i in range(n+1)]
            pencil.append(lift(c,u,v))
        even_pred = [set() for _ in range(4)]
        all_pred = [set() for _ in range(4)]
        directions = {}
    for s in range(1 << n):
        image = set()
        seen_kernel_zero = 0
        y = s
        while True:
            if all(sum(a[i][j] for j in bits(y)) % 2 == 0 for i in bits(s)):
                val = 0
                for j in bits(y):
                    val ^= p[j]
                image.add(val)
                seen_kernel_zero += val == 0
            if not y:
                break
            y = (y-1) & s
        actual_solver |= 1 in image
        extensions = [u for u in range(1 << probes)
                      if ((s.bit_count()+u.bit_count())%2 == 0 and pf(s | (u << n)))]
        needed = bool(extensions) and all(u & 1 for u in extensions)
        assert needed == (seen_kernel_zero == 1 and 1 in image)
        border_solver |= needed
        if probes == 3:
            X = s | ((s.bit_count()%2) << n)
            p0,p1 = pf0(X),pf1(X)
            assert bool(p1 and not p0) == needed
            assert det2(bin0,X) == bool(p0)
            assert det2(bin1,X) == bool(p1)
            Q = p0 ^ p1
            if p0 or Q:
                directions[X] = next((t for t in range(4) if p0 == mul(t,Q)), 4)
            Y = X ^ (1 << n)
            for t,D in enumerate(pencil):
                bt = mul(t,t)
                expect = p0 ^ mul(t,Q)
                odd = mul(1^bt,p0) ^ mul(bt,Q)
                evbit, odbit = det2(D,X), det2(D,Y)
                assert evbit == bool(expect) and odbit == bool(odd)
                if evbit:
                    even_pred[t].add(X)
                    all_pred[t].add(X)
                if odbit:
                    all_pred[t].add(Y)
            for t in (0,2,3):
                assert (X in all_pred[t]) == (Y in all_pred[t])
        checks += 1
    if probes == 3:
        for t,u in [(0,2),(0,3),(2,3)]:
            witnesses = {s for s,d in directions.items() if d in (t,u)}
            assert even_pred[t] ^ even_pred[u] == witnesses
            assert bool(all_pred[t] ^ all_pred[u]) == bool(witnesses)
    if exchange_example:
        family = even_pred[0] ^ even_pred[2]
        assert family == {5,6,9,12,15}
        assert all((6 ^ 4 ^ (1 << j)) not in family for j in [0,1,3])
    assert actual_solver == border_solver
    return checks


def main():
    rng = Random(197611)
    total = 0
    tests = 0
    for n in range(1,4):
        pairs = [(i,j) for i in range(n) for j in range(i)]
        for graphmask in range(1 << len(pairs)):
            a = [[0]*n for _ in range(n)]
            for f,(i,j) in enumerate(pairs):
                a[i][j] = a[j][i] = graphmask >> f & 1
            for labels in range(1 << (3*n)):
                p = [(labels >> (3*i)) & 7 for i in range(n)]
                total += check(a,p)
                tests += 1
    for _ in range(90):
        n, k = rng.randrange(4,8), rng.choice([2,3,3,3,4])
        a = [[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                a[i][j] = a[j][i] = rng.randrange(2)
        total += check(a,[rng.randrange(1 << k) for _ in range(n)],k)
        tests += 1
    check([[0,1,1],[1,0,0],[1,0,0]], [1,5,7], exchange_example=True)
    print(tests, "labelled matrices,", total, "principal supports, and mismatch exchange obstruction")

if __name__ == "__main__":
    main()
