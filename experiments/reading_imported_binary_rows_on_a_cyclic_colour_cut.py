"""Imported parities on one public surplus component, over F2.

Proof lines use sorted tuples of original names. A repeated name remains
a power unless a line explicitly subtracts the corresponding field row.
"""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor

import importing_individual_totals_on_a_signed_cubic_colour_pin as G


ZERO = frozenset()
ONE = frozenset([()])


def lit(i):
    return frozenset([(abs(i),)]) ^ (ONE if i < 0 else ZERO)


def add(xs):
    return reduce(xor,xs,ZERO)


def mul(*fs):
    def times(a,b):
        r = set()
        for x in a:
            for y in b:
                r ^= {tuple(sorted(x+y))}
        return frozenset(r)
    return reduce(times,fs,ONE)


class PC:
    """Stream a derivation. Allow only old names and binary linear steps."""
    def __init__(self):
        self.have = {ZERO}
        self.lines = Counter()
        self.mass = 0

    def line(self,f):
        assert not f or max(map(len,f)) <= 4
        self.have.add(f)
        self.lines[max(map(len,f),default=0)] += 1
        self.mass += len(f)
        return f

    def need(self,f):
        assert f in self.have, sorted(f)
        return f

    def sum(self,*fs):
        row = [self.need(f) for f in fs]
        if not row:
            return ZERO
        while len(row)>1:
            row = [self.line(a^b) for a,b in zip(row[::2],row[1::2])] + (
                [row[-1]] if len(row)%2 else [])
        return row[0]

    def times(self,f,*factors):
        self.need(f)
        levels = []
        for m in sorted(mul(*factors)):
            h = f
            for i in m:
                h = self.line(mul(h,lit(i)))
            levels.append(h)
        return self.sum(*levels)

    def boolean(self,f):
        # The square of an affine form uses only the individual field rows.
        assert all(len(t)<=1 for t in f)
        return self.sum(*(lit(i)^mul(lit(i),lit(i)) for m in f for i in m))


def signed_names(M):
    return [c.sites[r.bit_length()-1]*(-1 if r&m else 1)
            for c,(r,m) in zip(M.source.cores,M.local)]


def strips(M,key):
    """Reconstruct an order from row intersections. The order can reverse."""
    T = M.triples
    a = G.requested_index(M,key)
    for h,x,b,X,Z in G.cuts(M,key):
        if T[a][x] not in X or T[a][2] in Z or h<5:
            continue
        rows = G.buckets(T,range(len(T)),x)
        colours = G.buckets(T,range(len(T)),2)
        R = {i:rows[i] for i in X-{T[a][x]}}
        D = {i:{T[e][2] for e in E} for i,E in R.items()}
        if any(len(Y)!=3 or not Y<=Z for Y in D.values()):
            continue
        P = G.nx.Graph()
        P.add_nodes_from(R)
        P.add_edges_from((i,j) for i,j in combinations(R,2) if len(D[i]&D[j])==2)
        ends = [i for i in P if P.degree(i)==1]
        if not G.nx.is_connected(P) or Counter(dict(P.degree()).values())!={2:h-3,1:2}:
            continue
        order = list(G.nx.dfs_preorder_nodes(P,min(ends)))
        patterns = {frozenset(i for i in range(1,h) if (j-i)%h<=2):j
                    for j in range(h)}
        C = {}
        for z in Z:
            S = frozenset(k for k,i in enumerate(order,1) if z in D[i])
            if S in patterns:
                C[patterns[S]] = z
        if len(C)!=h:
            continue
        W = []
        for i,t in enumerate(order,1):
            lookup = {T[e][2]:e for e in R[t]}
            W.append(tuple(lookup[C[(i+j)%h]] for j in range(3)))
        deleted = set(rows[T[a][x]])-{a} | {b}
        if {e for z in Z for e in colours[z]} != {e for r in W for e in r}|deleted:
            continue
        yield a,b,rows[T[a][x]],W,{C[i]:colours[C[i]] for i in range(h)}


def prove(C,key,M,data,matrix):
    """matrix: lists of public colours in each extra binary parity row."""
    a,b,fixed,W,Z = data
    h = len(Z)
    names = signed_names(M)
    assert names[a]==key and all(any(z in I for I in matrix) for z in Z)
    P = PC()
    plus,times,Bool = P.sum,P.times,P.boolean
    X = list(map(lit,names))
    for j in names:
        P.line(lit(j)^mul(lit(j),lit(j)))
    # Exactly the free pure totalities, pair conflicts and padded unit used.
    for row in W:
        P.line(ONE^add(X[e] for e in row))
    removed = (set(fixed)-{a}) | {b}
    pairs = list(W)+list(Z.values())+[(a,e) for e in removed]
    for Q in pairs:
        for j,k in combinations(Q,2):
            P.line(mul(X[j],X[k]))
    unit = plus(*(P.line(mul(*(ONE^lit(j) for j in row)))
                  for row in G.force(C,key)[-4:]))
    assert unit==ONE^X[a]
    for e in removed:
        assert plus(times(unit,X[e]),mul(X[a],X[e]))==X[e]

    # Increasing j = 1,...,h-1 then column 0 in the final step h.
    U,V,D,L,B = ({} for _ in range(5))
    xx = {i:tuple(X[e] for e in row) for i,row in enumerate(W,1)}
    p = xx[h-1][2]
    raw = {z:ONE^add(X[e] for e in Q) for z,Q in Z.items()}
    slots = {z:j or h for j,z in enumerate(Z)}
    for z,i in slots.items():
        U[i] = (p if i==1 else xx[i-1][1]^(xx[i-2][2] if i>=3 else ZERO))
        V[i] = (ZERO if i==1 else xx[i-1][2])
        D[i] = ONE^U[i]^(xx[i][0] if i<h else ZERO)
        assert raw[z]^D[i]==add(X[e] for e in removed if e in Z[z])
        L[i] = mul(ONE^U[i],ONE^V[i])
        B[i] = mul(U[i],V[i])
    assert V[h]==p
    assert plus(*(ONE^x^y^z for x,y,z in xx.values()))==ONE^add(D.values())

    for i,(x,y,z) in xx.items():
        u,v,d = U[i],V[i],D[i]
        s = ONE^x^y^z
        xu = P.need(mul(x,p)) if i==1 else plus(
            mul(x,xx[i-1][1]),mul(x,xx[i-2][2]) if i>=3 else ZERO)
        assert xu==mul(x,u)
        vy,yz = P.need(mul(v,y)),P.need(mul(y,z))
        # Falling L, rising B, and the four marked local identities.
        lt = plus(times(s,ONE^v),yz,vy)
        assert lt==L[i+1]^mul(x,ONE^v)
        assert plus(lt,times(xu,ONE^v))==L[i+1]^mul(x,L[i])
        assert plus(times(s,u,v),times(xu,v),times(vy,u),times(yz,u))==B[i]^mul(u,B[i+1])
        dx = plus(Bool(x),xu)
        du = plus(Bool(u),xu)
        assert times(du,v)==mul(d,B[i])
        assert plus(times(lt,d),times(dx,ONE^v))==mul(d,L[i+1])
        assert times(du,ONE^v)==mul(d,L[i]^ONE^v)
        assert plus(times(yz,d),times(s,d,v),times(dx,v),times(vy,d))==mul(d,B[i+1]^v)

    assert Bool(p)==mul(p,L[1])
    assert times(Bool(p),U[h])==mul(ONE^p,B[h])
    assert times(Bool(U[h]),V[h])==mul(D[h],B[h])
    assert times(Bool(U[h]),ONE^p)==mul(D[h],L[h]^ONE^p)
    for i,(x,y,z) in xx.items():
        for t in [p]+[D[j] for j in range(1,i)]:
            assert plus(times(mul(t,L[i]),x),
                        times(L[i+1]^mul(x,L[i]),t))==mul(t,L[i+1])
    for i in reversed(xx):
        for t in [ONE^p]+[D[j] for j in range(i+1,h+1)]:
            assert plus(times(mul(t,B[i+1]),U[i]),
                        times(B[i]^mul(U[i],B[i+1]),t))==mul(t,B[i])

    def left(i,t):
        assert plus(times(mul(t,L[i]),D[i]),
                    times(mul(D[i],L[i]^ONE^V[i]),t))==mul(t,D[i],ONE^V[i])
        return mul(t,D[i],ONE^V[i])

    def right(i,t):
        if i==h:
            assert t==ONE^p
            return times(Bool(p),D[h])
        return plus(times(mul(t,B[i+1]),D[i]),
                    times(mul(D[i],B[i+1]^V[i]),t))

    for j,k in combinations(sorted(D),2):
        dj,dk = D[j],D[k]
        first = plus(times(left(j,p),dk),times(right(j,dk),p))
        last = plus(times(left(k,dj),ONE^p),times(right(k,ONE^p),dj))
        assert plus(first,last)==mul(dj,dk)
    quartic = P.lines.copy()
    residual = []
    for I in matrix:
        t = P.line(add(raw[z] for z in I))
        residual.append(plus(t,*(X[e] for e in removed for z in I if e in Z[z])))
    for z,j in slots.items():
        r = next(i for i,I in enumerate(matrix) if z in I)
        cut = times(residual[r],D[j])
        assert plus(cut,Bool(D[j]),*(mul(D[j],D[slots[u]]) for u in matrix[r] if u!=z))==D[j]
    assert plus(ONE^add(D.values()),*D.values())==ONE
    return sum(P.lines.values()),P.mass,quartic[4]


def span_counts(h,k):
    """All different donated subspaces, including the zero choice."""
    last = (1<<k)-1
    cols = [1+j%last for j in range(h)]
    spaces = {frozenset([0])}
    for w in range(1,last+1):
        spaces |= {U | {u^w for u in U} for U in spaces}
    sizes = Counter()
    for U in spaces:
        missed = {v for v in cols if not any((w&v).bit_count()%2 for w in U)}
        assert len(missed)==(1<<k)//len(U)-1
        sizes[len(U).bit_length()-1] += 1
    return cols,sorted(sizes.items())


def run(h):
    F = G.duads() if h==15 else G.old.pattern(h)
    T,a,b = G.enlarged(F)
    k = (h+1).bit_length()-1
    cols,w = span_counts(h,k)
    counts = [sum((c&v).bit_count()%2 for c in cols) for v in range(1,1<<k)]
    print('block, rank, spaces, weights',h,k,w,(min(counts),max(counts)),flush=True)
    for seed in (37,38):
        C,K = G.transformed(G.printed_rows(len(T)//3,T),G.Random(seed))
        key = K[3*a+1]
        # Supply only the signed clauses and the request to recover the path.
        M = G.RainbowSource(C)
        data, = strips(M,key)
        Z = data[-1]
        labels = list(Z)[1:]+list(Z)[:1]
        matrix = [[z for z,c in zip(labels,cols) if c>>t&1] for t in range(k)]
        lines,mass,quartic = prove(C,key,M,data,matrix)

        # Only the lower-bound test gets the old numbering. Check each
        # missing coordinate, even if several coordinates have the same label.
        inv = {K[3*e+1]:e for e in range(len(T))}
        order = [inv[i] for i in signed_names(M)]
        assert (order[data[0]],order[data[1]])==(a,b)
        checks = 0
        for z,c in zip(labels,cols):
            v = T[order[Z[z][0]]][2]-h
            assert 0<=v<h
            A,var = G.project(F,{},v)
            G.validate(T,A,var,0,v)
            assert all(sum(A[order[e]]==1 for e in Z[u])==int(z!=u)
                       and all(abs(A[order[e]])==1 for e in Z[u]) for u in Z)
            assert sum((z in I)<<t for t,I in enumerate(matrix))==c
            P = G.old.translate(A,K)
            P[len(K)+1] = P[len(K)+2] = -1
            check = G.old.check_source(G.force(C,key),P,var)
            assert sum(check.values())==len(C)+4
            checks += sum(check.values())
        word = G.old.recover(C)
        assert word and not G.literal_score(C,word)
        extended = word|{len(word)+1:0,len(word)+2:1}
        assert not G.literal_score(G.force(C,-key),extended)
        assert G.literal_score(G.force(C,key),extended)==1
        print('seed, pin, clauses, lines, mass, quartic, checked',
              seed,key,len(C)+4,lines,mass,quartic,checks,flush=True)


if __name__=='__main__':
    assert __debug__
    for h in (5,7,15,30):
        run(h)
