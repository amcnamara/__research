"""Finite checks for projective radical classes of minimal quaternary discrepancies."""

from itertools import combinations, permutations, product
from functools import lru_cache
from random import Random

from quaternary_binary_line import pivot_via_pf, plus, wedge
from quaternary_descent import scaled_pair
from terminal_pfaffian_minors import bits, mul, pfaffian


def add_all(values):
    acc = 0
    for x in values:
        acc ^= x
    return acc


@lru_cache(None)
def det(flat):
    if not flat:
        return 1
    size = int(len(flat)**0.5)
    if size == 1:
        return flat[0]
    return add_all(mul(flat[j], det(tuple(flat[i*size+k]
                   for i in range(1,size) for k in range(size) if k != j)))
                   for j in range(size))


@lru_cache(None)
def obstruction(flat):
    # det(H+t J) is affine in t, so distinct evaluations detect its slope.
    return det(flat) != 0 and det(flat) == det(tuple(x ^ 1 for x in flat))


def valid_extension(h):
    n = len(h)
    for k in (2,3):
        choices = tuple(combinations(range(n), k))
        for r in choices:
            for c in choices:
                if n-1 not in r and n-1 not in c:
                    continue
                if obstruction(tuple(h[i][j] for i in r for j in c)):
                    return False
    return True


@lru_cache(None)
def orders(n):
    return tuple(permutations(range(n)))


def canonical(h):
    n = len(h)
    # Permuting the three nonzeros acts by scaling and/or field conjugation.
    best = None
    for order in orders(n):
        mapping = {0:0}
        seq = []
        for i in order:
            for j in order:
                x = h[i][j]
                if x not in mapping:
                    mapping[x] = len(mapping)
                seq.append(mapping[x])
        chart = tuple(seq)
        if best is None or chart < best:
            best = chart
    return best


def extend_charts(charts, n):
    nxt = set()
    pairs = tuple(permutations((1,2,3),2))
    attempted = 0
    for old in charts:
        for new in product(pairs, repeat=n):
            attempted += 1
            h = [list(old[i*n:(i+1)*n]) + [new[i][0]] for i in range(n)]
            h.append([a[1] for a in new] + [0])
            if valid_extension(h):
                nxt.add(canonical(h))
    return nxt, attempted


def check_phase_matchings():
    charts = {(0,)}
    counts = [len(charts)]
    attempts = []
    n = 1
    while charts and n <= 5:
        charts, count = extend_charts(charts, n)
        counts.append(len(charts))
        attempts.append(count)
        n += 1
    return counts, attempts


@lru_cache(None)
def has_bordered_obstruction(flat):
    """Independent alternative to the determinant finite difference."""
    n = int(len(flat)**0.5)
    rim = [list(flat[i*n:i*n+n])+[1] for i in range(n)]+[[1]*n+[0]]
    off = [[0]*(n+1)+row for row in rim]+[list(row)+[0]*(n+1) for row in zip(*rim)]
    pf = pfaffian(off)
    full = (1 << len(off))-1
    return pf(full) == 0 and pf(full ^ (1 << n) ^ (1 << (2*n+1))) != 0


def exhaustive_four():
    order = list(combinations(range(4),2))
    index_pairs = [(r,c) for size in (2,3)
                   for r in combinations(range(4),size) for c in combinations(range(4),size)]
    rejected = 0
    for profile in product(permutations((1,2,3),2),repeat=6):
        h = [[0]*4 for _ in range(4)]
        for (i,j),(a,b) in zip(order,profile):
            h[i][j],h[j][i] = a,b
        assert any(has_bordered_obstruction(tuple(h[i][j] for i in r for j in c))
                   for r,c in index_pairs)
        rejected += 1
    return rejected


def bipartite(h):
    n = len(h)
    return [[0]*n+list(row) for row in h]+[list(row)+[0]*n for row in zip(*h)]


def pencil_from_inverse(h,gamma):
    n = len(h)
    b = bipartite(h)
    full = (1 << (2*n))-1
    c1 = pivot_via_pf(b,full)
    u = [add_all(row[:n]) for row in c1]
    v = [mul(gamma,add_all(row[n:])) for row in c1]
    return plus(c1,wedge(u,v)),c1


def check_examples():
    # Shifting the matching colour to 1 gives a nonzero phase attaining the bound.
    h0 = [[0,1,1,0],[2,0,2,0],[3,3,0,3],[0,0,1,0]]
    h = [[x ^ 1 for x in row] for row in h0]
    c0,c1 = pencil_from_inverse(h,3)
    assert scaled_pair([c0]) is None
    den,num = pfaffian(c0),pfaffian(c1)
    assert [s for s in range(256) if num(s) and not den(s)] == [255]
    assert all((h[i][j] == 1) == (i == j) for i,j in product(range(3),repeat=2))
    rng = Random(4481)
    tested = pos = full_minimal = 0
    for _ in range(200):
        n = rng.randrange(2,5)
        a,b = rng.sample(range(4),2)
        h = [[rng.choice((a,b)) for _ in range(n)] for _ in range(n)]
        if not det(tuple(v for row in h for v in row)):
            continue
        c0,c1 = pencil_from_inverse(h,rng.randrange(1,4))
        den,num = pfaffian(c0),pfaffian(c1)
        full = (1 << (2*n))-1
        discrep = {s for s in range(full+1) if num(s) and not den(s)}
        short = {full} | {full ^ (1 << i) ^ (1 << (n+j))
                          for i,j in product(range(n),repeat=2)}
        assert bool(discrep) == bool(discrep & short)
        if full in discrep:
            alternating_rectangle = any(h[i][j] == h[k][t] and h[i][t] == h[k][j]
                                        and h[i][j] != h[i][t]
                                        for i,k in combinations(range(n),2)
                                        for j,t in combinations(range(n),2))
            assert (discrep == {full}) == (not alternating_rectangle)
            full_minimal += discrep == {full}
        tested += 1
        pos += bool(discrep)
    return tested,pos,full_minimal


def check_complements():
    rng = Random(597)
    tested = minimal = 0
    for _ in range(120):
        n = rng.choice((2,4,6,8))
        c1 = [[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            c1[i][j] = c1[j][i] = rng.randrange(4)
        full = (1 << n)-1
        num = pfaffian(c1)
        if not num(full):
            continue
        b = pivot_via_pf(c1,full)
        u,v = ([rng.randrange(4) for _ in range(n)] for _ in range(2))
        c0 = plus(c1,wedge(u,v))
        den = pfaffian(c0)
        r,s = ([add_all(mul(x,y) for x,y in zip(row,col)) for row in b] for col in (u,v))
        d = 1 ^ add_all(mul(x,y) for x,y in zip(u,s))
        big = [row+[x,y] for row,x,y in zip(b,r,s)]+[r+[0,d],s+[d,0]]
        border = pfaffian(big)
        for mask in range(full+1):
            assert den(full ^ mask) == mul(num(full),border(mask | (3 << n)))
            tested += 1
        if not d and all(not num(sub) or den(sub) for sub in range(full)):
            minimal += 1
            assert all(x or y for x,y in zip(r,s))
            assert not any(b[i][j] and mul(r[i],s[j]) == mul(r[j],s[i])
                           for i,j in combinations(range(n),2))
    return tested,minimal


if __name__ == '__main__':
    print('canonical chart counts and extensions:', check_phase_matchings())
    print('raw four-vertex-pair profiles rejected:', exhaustive_four())
    print('two-value pencils, accepting, full minimal:', check_examples())
    print('complement identities, minimal full examples:', check_complements())
