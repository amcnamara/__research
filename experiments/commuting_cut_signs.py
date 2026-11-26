"""Direct tests for short anchors and commuting determinant evaluations over GF(4)."""
from itertools import combinations, permutations, product
from random import Random
from functools import reduce
from operator import xor

from paired_grassmann_weights import rank


def add(values):
    return reduce(xor, values, 0)


def mul(a,b):
    x = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return x ^ (7 if x & 4 else 0)


def times(values):
    return reduce(mul, values, 1)


def mm(A,B):
    return [[add(mul(a,b) for a,b in zip(row,col)) for col in zip(*B)] for row in A]


def ident(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def inv(A):
    n = len(A)
    work = [r+s for r,s in zip(A,ident(n))]
    for k in range(n):
        p = next((i for i in range(k,n) if work[i][k]), None)
        if p is None:
            return None
        work[k],work[p] = work[p],work[k]
        mult = mul(work[k][k], work[k][k])
        work[k] = [mul(mult,x) for x in work[k]]
        for i in range(n):
            if i != k:
                a = work[i][k]
                work[i] = [u ^ mul(a,v) for u,v in zip(work[i],work[k])]
    return [r[n:] for r in work]


def bit_index(word, sites):
    return sum((word >> j & 1) << i for i,j in enumerate(sites))


def outside_matrix(table,n,L,R,weights):
    result = [[0]*(1<<len(R)) for _ in range(1<<len(L))]
    for w in range(1<<n):
        if table >> w & 1:
            result[bit_index(w,L)][bit_index(w,R)] ^= times(
                v[w >> i & 1] for i,v in weights.items())
    return result


def submatrix(M, rows, cols):
    return [[M[i][j] for j in cols] for i in rows]


def extract(table,n,L,R,r):
    out = [i for i in range(n) if i not in L+R]
    for t in product(range(4),repeat=len(out)):
        weight = {i:(1,u) for i,u in zip(out,t)}
        full = outside_matrix(table,n,L,R,weight)
        for rows in combinations(range(len(full)),r):
            for cols in combinations(range(len(full[0])),r):
                M = submatrix(full,rows,cols)
                Mi = inv(M)
                if Mi is None:
                    continue
                D = {}
                for i in out:
                    for b in range(2):
                        pert = dict(weight)
                        pert[i] = (1-b,b)
                        D[i,b] = mm(Mi,submatrix(outside_matrix(table,n,L,R,pert),rows,cols))
                for a in D.values():
                    for b in D.values():
                        assert mm(a,b)==mm(b,a)
                left = [[row[j] for j in cols] for row in full]
                right = mm(Mi,[full[i] for i in rows])
                return out,left,right,D
    raise AssertionError("anchor minor vanished on the full GF(4) grid")


def allcut(table,n):
    best = 0
    for m in range(1<<n):
        L = [i for i in range(n) if m>>i&1]
        R = [i for i in range(n) if not m>>i&1]
        M = outside_matrix(table,n,L,R,{})
        best = max(best, rank(sum(x<<i for i,x in enumerate(row)) for row in M))
    return best


def test_anchors():
    checks = 0
    # For each nontrivial three-site tensor all maximal ranks are 1 or 2.
    n = 3
    for t in range(1,256):
        r = allcut(t,n)
        choices = (([],[]),) if r==1 else [([i],[j]) for i,j in combinations(range(n),2)]
        for L,R in choices:
            try:
                out,left,right,D = extract(t,n,L,R,r)
            except AssertionError as error:
                if 'anchor minor vanished' in str(error):
                    continue
                raise
            for w in range(1<<n):
                v = [left[bit_index(w,L)]]
                for i in out:
                    v = mm(v,D[i,w>>i&1])
                assert mm(v,right)[0][bit_index(w,R)] == t>>w&1
                checks += 1
            break
        else:
            raise AssertionError((n,t))
    return checks


def test_ring():
    rng = Random(78)
    n = 6
    L,R = [0],[1]
    bits = range(1 << n)
    # Split, non-semisimple and nonsplit rank-two examples, with four commuting sites.
    tables = [sum(1<<x for x in bits if x in (0, (1 << n)-1)),
              sum(1<<x for x in bits if x.bit_count()==1),
              sum(1<<x for x in bits if x.bit_count()%3!=0)]
    checks = 0
    for table in tables:
        r = allcut(table,n)
        assert r == 2
        out,left,right,D = extract(table,n,L,R,r)
        for _ in range(12):
            H = [rng.randrange(1<<n) for _ in range(2*n)]
            expected = add(int(rank([H[2*i+(w>>i&1)] for i in range(n)]) == n)
                           for w in bits if table>>w&1)
            got = 0
            for a,b in product(range(2),repeat=2):
                anchor_cols = [H[a],H[2+b]]
                if rank(anchor_cols)!=2:
                    continue
                # Complete the two independent columns to a basis and form the quotient.
                basis = anchor_cols[:]
                for k in range(n):
                    if rank(basis+[1<<k])>len(basis):
                        basis.append(1<<k)
                projection = {add(basis[i] for i in range(n) if s>>i&1):s>>2 for s in bits}
                q = len(out)
                det = [[0]*r for _ in range(r)]
                for perm in permutations(range(q)):
                    term = ident(r)
                    for i,row in zip(out,perm):
                        entry = [[add(D[i,c][s][v] for c in range(2)
                                      if projection[H[2*i+c]]>>row&1)
                                  for v in range(r)] for s in range(r)]
                        term = mm(term,entry)
                    det = [[x^y for x,y in zip(v,w)] for v,w in zip(det,term)]
                got ^= mm(mm([left[a]],det),right)[0][b]
            assert got == expected
            checks += 1
    return checks


if __name__ == "__main__":
    print("Recovered short-anchor coefficients:", test_anchors())
    print("Commutative determinant against literal enumeration:", test_ring())
