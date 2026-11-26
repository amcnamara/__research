"""Exact finite checks for noncentral face contraction and twisted paired wires."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import prod
from random import Random


class Group:
    def __init__(self, table, reps):
        self.n = len(table)
        self.mul = table
        self.inv = [row.index(0) for row in table]
        self.reps = reps
        self.unit = [1]+[0]*(self.n-1)

    def word(self, word):
        v = 0
        for x in word:
            v = self.mul[v][x]
        return v

    def conv(self, a, b):
        c = [0]*self.n
        for i,j in product(range(self.n),repeat=2):
            c[self.mul[i][j]] += a[i]*b[j]
        return c


def symmetric():
    elements = list(permutations(range(3)))
    table = [[elements.index(tuple(a[b[j]] for j in range(3))) for b in elements] for a in elements]
    signs = [(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)) for p in elements]
    # Columns are images of e_0-e_2 and e_1-e_2, in that basis.
    standard = [[[int(p[j]==i)-int(p[2]==i) for j in range(2)] for i in range(2)]
                for p in elements]
    return Group(table, [[[ [1] ]] * 6, [[[s]] for s in signs], standard])


def elementary(k):
    n = 1 << k
    return Group([[a^b for b in range(n)] for a in range(n)],
                 [[[ [(-1)**((a&b).bit_count()%2)] ] for b in range(n)] for a in range(n)])


def cycles(perm):
    left = set(range(len(perm)))
    result = []
    while left:
        d = min(left)
        c = []
        while d in left:
            c.append(d)
            left.remove(d)
            d = perm[d]
        result.append(c)
    return result


def connected(perm):
    seen, todo = {0},[0]
    while todo:
        d = todo.pop()
        for k in (d^1,perm[d]):
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return len(seen)==len(perm)


def positive(G, gamma, weights):
    E = len(gamma)//2
    faces = cycles(gamma)
    vertices = cycles([gamma[d^1] for d in range(2*E)])
    genus = (2-len(vertices)+E-len(faces))//2
    ws = [G.unit]*(2*E)
    for face,w in zip(faces,weights):
        ws[face[0]] = [w[G.inv[h]] for h in range(G.n)]
    out = G.unit
    for vertex in vertices:
        b = G.unit
        for d in vertex:
            b = G.conv(b,ws[d])
        avg = [0]*G.n
        for h,a in product(range(G.n),repeat=2):
            avg[G.word([h,a,G.inv[h]])] += b[a]
        out = G.conv(out,avg)
    comm = [0]*G.n
    for a,b in product(range(G.n),repeat=2):
        comm[G.word([a,b,G.inv[a],G.inv[b]])] += 1
    for _ in range(genus):
        out = G.conv(out,comm)
    assert out[0]%G.n == 0
    return out[0]//G.n


def brute(groups, faces, weights, edge_lists):
    total = 0
    for pairs in product(*edge_lists):
        darts = [z for pair in pairs for z in pair]
        total += prod(w[g.word(darts[d] for d in f)] for g,f,w in zip(groups,faces,weights))
    return total


def stranding(G, H, ri, rj, pairs):
    r, s = G.reps[ri],H.reps[rj]
    d, e = len(r[0]),len(s[0])
    if len(pairs) == 1:
        x,y = pairs[0]
        return [((0,1),{(a,b):r[x][a][b] for a,b in product(range(d),repeat=2)}),
                ((2,3),{(a,b):s[y][a][b] for a,b in product(range(e),repeat=2)})]
    # The four-index edge sum, with locally independent basis conventions.
    table = {(a,b,c,k):sum(r[x][a][b]*s[y][c][k] for x,y in pairs)
             for a,b,c,k in product(range(d),range(d),range(e),range(e))}
    if not any(table.values()):
        return []
    assert d == e
    for order in ((0,2,1,3),(0,3,1,2)):
        ks = list(product(range(d),repeat=2))
        mat = {}
        for ij,v in table.items():
            i,j,k,l = (ij[t] for t in order)
            mat[(i,j),(k,l)] = v
        i0,j0 = next(key for key,value in mat.items() if value)
        L = {i:mat[i,j0] for i in ks}
        R = {j:Fraction(mat[i0,j],mat[i0,j0]) for j in ks}
        if all(mat[i,j] == L[i]*R[j] for i,j in product(ks,repeat=2)):
            return [(order[:2],L),(order[2:],R)]
    raise AssertionError("non-simple edge")


def trace_cycles(edges, dims):
    # Each index occurs in two matrix factors. Products are kept in their local order.
    adjacency = defaultdict(list)
    for k,(u,v,_) in enumerate(edges):
        adjacency[u].append(k)
        adjacency[v].append(k)
    assert all(len(xs)==2 for xs in adjacency.values())
    remaining = set(range(len(edges)))
    total = 1
    while remaining:
        k = min(remaining)
        start = edges[k][0]
        current = start
        size = dims[start]
        matrix = [[int(i==j) for j in range(size)] for i in range(size)]
        while k in remaining:
            remaining.remove(k)
            u,v,T = edges[k]
            reverse = current != u
            other = u if reverse else v
            matrix = [[sum(matrix[i][j] * (T[l,j] if reverse else T[j,l])
                           for j in range(dims[current])) for l in range(dims[other])]
                      for i in range(size)]
            current = other
            k = next((l for l in adjacency[current] if l in remaining), -1)
        assert current == start
        total *= sum(matrix[i][i] for i in range(size))
    return total


def fourier(groups, faces, weights, edge_lists):
    where = {d:f for f,face in enumerate(faces) for d in face}
    next_d = {d:face[(j+1)%len(face)] for face in faces for j,d in enumerate(face)}
    result = 0
    for labels in product(*(range(len(G.reps)) for G in groups)):
        factors, dims = [],{}
        scalar = Fraction(1)
        for index,(G,face,w) in enumerate(zip(groups,faces,weights)):
            ir = G.reps[labels[index]]
            dim = len(ir[0])
            scalar *= Fraction(dim,G.n)
            for t in face:
                dims[2*t] = dims[2*t+1] = dim
                M = {(i,j):sum(w[x]*ir[G.inv[x]][i][j] for x in range(G.n)) if t==face[0] else int(i==j)
                     for i,j in product(range(dim),repeat=2)}
                factors.append((2*t,2*t+1,M))
        for i,pairs in enumerate(edge_lists):
            a,b = 2*i,2*i+1
            f,g = where[a],where[b]
            strands = stranding(groups[f],groups[g],labels[f],labels[g],pairs)
            if not strands:
                break
            ids = [2*a+1,2*next_d[a],2*b+1,2*next_d[b]]
            for (u,v),M in strands:
                factors.append((ids[u],ids[v],M))
        else:
            result += scalar*trace_cycles(factors,dims)
    return result


def surfaces():
    rng = Random(60221)
    G = symmetric()
    ordinary = twisted = 0
    for e in range(1,5):
        for _ in range(12):
            gamma = list(range(2*e))
            while True:
                rng.shuffle(gamma)
                if connected(gamma):
                    break
            faces = cycles(gamma)
            ws = [[rng.randrange(3) for _ in range(G.n)] for _ in faces]
            gs = [G]*len(faces)
            basic = [[(x,G.inv[x]) for x in range(G.n)]]*e
            expect = brute(gs,faces,ws,basic)
            assert positive(G,gamma,ws) == expect
            ordinary += 1
            if e>3:
                continue
            where = {d:f for f,face in enumerate(faces) for d in face}
            gs = [G if rng.randrange(3) else elementary(1) for _ in faces]
            ws = [[rng.randrange(3) for _ in range(g.n)] for g in gs]
            relations = []
            for i in range(e):
                H,K = gs[where[2*i]],gs[where[2*i+1]]
                if H.n == K.n:
                    a = rng.randrange(H.n)
                    inv = rng.randrange(2)
                    pairs = [(x,K.word([a,K.inv[x] if inv else x,K.inv[a]])) for x in range(H.n)]
                else:
                    sign = [int(z[0][0]<0) for z in G.reps[1]]
                    pairs = [(x,sign[x]) if H.n==6 else (sign[x],x) for x in range(6)]
                relations.append(pairs)
            assert brute(gs,faces,ws,relations) == fourier(gs,faces,ws,relations)
            twisted += 1
    # A genuine outer automorphism transports the nontrivial binary characters.
    K = elementary(2)
    pair = [(x,((x&1)<<1) ^ (x>>1)) for x in range(4)]
    fs = [[0,2],[1,3]]
    w = [[1,2,0,1],[0,1,3,0]]
    es = [pair,[(x,x) for x in range(4)]]
    assert brute([K,K],fs,w,es) == fourier([K,K],fs,w,es)
    # Arbitrary independent noises, including genuinely noncoset supports.
    for t in range(7):
        fs = [[0,2,4],[5,3,1]]
        ws = [[rng.randrange(3) for _ in range(6)] for _ in fs]
        es = []
        for i in range(3):
            left = rng.sample(range(6),2 if (i+t)%2 else 3)
            right = rng.sample(range(6),1+(i==1))
            es.append([(x,G.word([a,G.inv[x],b])) for x,a,b in product(range(6),left,right)])
        assert brute([G,G],fs,ws,es) == fourier([G,G],fs,ws,es)
    return ordinary,twisted+8


def gauges_and_latin():
    G = symmetric()
    rng = Random(12457)
    latin = 0
    for _ in range(30):
        maps = [rng.sample(range(6),6) for _ in range(3)]
        a,b,c = maps
        T = [[c[G.mul[a[i]][b[j]]] for j in range(6)] for i in range(6)]
        left = [T[i][0] for i in range(6)]
        right = T[0]
        recovered = [[T[left.index(i)][right.index(j)] for j in range(6)] for i in range(6)]
        assert all(recovered[recovered[i][j]][k] == recovered[i][recovered[j][k]]
                   for i,j,k in product(range(6),repeat=3))
        latin += 1
    valid = 0
    for p in permutations(range(6)):
        alpha = [G.mul[G.inv[p[0]]][x] for x in p]
        hw = all(alpha[G.mul[x][y]] in (G.mul[alpha[x]][alpha[y]],G.mul[alpha[y]][alpha[x]])
                 for x,y in product(range(6),repeat=2))
        morph = any(all(alpha[G.mul[x][y]] == G.mul[alpha[y] if rev else alpha[x]][alpha[x] if rev else alpha[y]]
                        for x,y in product(range(6),repeat=2)) for rev in (0,1))
        assert hw == morph
        valid += int(hw)
    # Two triangular disk faces on the sphere: all flat assignments determined by a tree.
    faces = [[0,2,4],[5,3,1]]
    basic = [[(x,G.inv[x]) for x in range(6)]]*3
    ident = [1,0,0,0,0,0]
    counts = []
    for bad,inside in [(False,True),(True,True),(False,False)]:
        ws = [ident, [0,1,0,0,0,0] if bad else ident]
        restricted = [list(q) for q in basic]
        restricted[0] = [restricted[0][2]]
        if inside:
            restricted[1] = [restricted[1][3]]
        counts.append(brute([G,G],faces,ws,restricted))
    assert counts == [1,0,6]
    return latin,valid,counts


def raw_tetrahedron():
    G = symmetric()
    rng = Random(27291)
    bit_ids = rng.sample(range(1,19),18)
    ports = [bit_ids[3*i:3*i+3] for i in range(6)]
    codes = [rng.sample(range(8),6) for _ in ports]
    # Tetrahedral faces: edges are 01,02,03,12,13,23 in that order.
    oriented = [[(0,1),(3,1),(1,-1)],[(2,1),(4,-1),(0,-1)],
                [(1,1),(5,1),(2,-1)],[(4,1),(5,-1),(3,-1)]]
    out = []
    for bad, released in [(False,False),(True,False),(False,True)]:
        clauses = set()
        def table(ids, allowed):
            for word in range(1 << len(ids)):
                if word not in allowed:
                    clauses.add(tuple(sorted(-v if word>>j&1 else v for j,v in enumerate(ids))))
        for f,es in enumerate(oriented):
            allowed = set()
            for xs in product(range(6), repeat=3):
                if G.word(x if sign == 1 else G.inv[x] for x,(_,sign) in zip(xs,es)) == int(bad and f == 0):
                    allowed.add(sum(codes[edge][x] << (3*j) for j,(x,(edge,_)) in enumerate(zip(xs,es))))
            table(sum([ports[edge] for edge,_ in es],[]),allowed)
        for edge in ([0,1] if released else [0,1,2]):
            table(ports[edge],{codes[edge][(edge+1)%6]})
        # From here only the raw clauses and the fixed alphabet bound are used.
        tables = defaultdict(set)
        for clause in clauses:
            scope = tuple(sorted(map(abs,clause)))
            forbidden = sum(1<<i for i,v in enumerate(scope) if -v in clause)
            tables[scope].add(forbidden)
        face_scopes = sorted(s for s in tables if len(s)==9)
        twins = defaultdict(list)
        for v in sorted(set(v for scope in face_scopes for v in scope)):
            twins[tuple(i for i,scope in enumerate(face_scopes) if v in scope)].append(v)
        blocks = sorted(tuple(vs) for vs in twins.values())
        assert len(blocks)==6 and all(len(vs)==3 for vs in blocks)
        incidences = defaultdict(list)
        faces = []
        for scope in face_scopes:
            incident = [j for j,p in enumerate(blocks) if set(p)<=set(scope)]
            seen = set()
            for bits in set(range(512))-tables[scope]:
                seen.add(tuple(sum(((bits>>scope.index(v))&1)<<k for k,v in enumerate(blocks[j]))
                               for j in incident))
            T = {(a,b):c for a,b,c in seen}
            X,Y,Z = [sorted({u[j] for u in seen}) for j in range(3)]
            assert [len(X),len(Y),len(Z),len(T),len(seen)] == [6,6,6,36,36]
            ax = {a:T[a,Y[0]] for a in X}
            by = {b:T[X[0],b] for b in Y}
            M = {(ax[a],by[b]):c for a,b,c in seen}
            iso = None
            for perm in permutations(range(6)):
                P = dict(zip(Z,perm))
                if all(P[c] == G.mul[P[a]][P[b]] for (a,b),c in M.items()):
                    iso = P
                    break
            assert iso is not None
            maps = [{a:iso[v] for a,v in ax.items()},{b:iso[v] for b,v in by.items()},
                    {z:G.inv[iso[z]] for z in Z}]
            ds = []
            for edge,mp in zip(incident,maps):
                ds.append(2*edge+len(incidences[edge]))
                incidences[edge].append(mp)
            faces.append(ds)
        pairs = []
        for j,block in enumerate(blocks):
            a,b = incidences[j]
            forbidden = tables.get(block,set())
            pairs.append([(a[x],b[x]) for x in a if x not in forbidden])
        weights = [[1]+[0]*5 for _ in faces]
        answer = fourier([G]*4,faces,weights,pairs)
        assert answer == brute([G]*4,faces,weights,pairs)
        out.append(int(answer))
    assert out == [1,0,6]
    return out


def gauge_lists():
    G = symmetric()
    rng = Random(66491)
    histogram = Counter()
    for trial in range(35):
        n = 4
        gamma = list(range(2*n))
        while True:
            rng.shuffle(gamma)
            if connected(gamma):
                break
        faces = cycles(gamma)
        vs = cycles([gamma[d^1] for d in range(2*n)])
        loc = {d:i for i,C in enumerate(vs) for d in C}
        ep = [(loc[2*j],loc[gamma[2*j]]) for j in range(n)]
        marks = set()
        weights = []
        for f,C in enumerate(faces):
            if f == 0 and trial % 2:
                weights.append([rng.randrange(3) for _ in range(G.n)])
                marks.add(loc[C[0]])
            else:
                weights.append([1,0,0,0,0,0])
        B = list(range(1+trial%3))
        lists = {j:[rng.randrange(3) for _ in range(G.n)] for j in B}
        vertices = sorted(set(v for j in B for v in ep[j]))
        # Flood from marked roots, then one new root for each untouched component.
        roots = set(vertices)&marks
        visited = set(roots)
        tree = {}
        def flood(work):
            while work:
                u = work.pop()
                for j in B:
                    a,b = ep[j]
                    if u not in (a,b):
                        continue
                    v = b if u == a else a
                    if v not in visited:
                        visited.add(v)
                        tree[v] = (u,j)
                        work.append(v)
        flood(list(roots))
        for v in vertices:
            if v not in visited:
                roots.add(v)
                visited.add(v)
                flood([v])
        chords = [j for j in B if j not in {e for _,e in tree.values()}]
        histogram[len(chords)] += 1
        def base_count(fixed,with_lists):
            result = 0
            opts = [[fixed[j]] if j in fixed else range(G.n) for j in range(n)]
            for vals in product(*opts):
                darts = [a for x in vals for a in (x,G.inv[x])]
                val = prod(w[G.word(darts[d] for d in C)] for w,C in zip(weights,faces))
                result += val*(prod(lists[j][vals[j]] for j in B) if with_lists else 1)
            return result
        total = 0
        cover = sorted(set(ep[j][0] for j in chords)-roots)
        for ks in product(range(G.n),repeat=len(chords)):
            canonical = {e:0 for _,e in tree.values()}
            canonical.update(zip(chords,ks))
            orbit_weight = 0
            for hs in product(range(G.n),repeat=len(cover)):
                fix = {v:0 for v in roots}
                fix.update(zip(cover,hs))
                unary = {v:[int(v not in fix or fix[v]==x) for x in range(G.n)] for v in vertices}
                for j in chords:
                    a,b = ep[j]
                    for x in range(G.n):
                        unary[b][x] *= lists[j][G.word([G.inv[fix[a]],canonical[j],x])]
                for v in reversed(tree):
                    par,j = tree[v]
                    for h in range(G.n):
                        acc = 0
                        for x in range(G.n):
                            u,w = (h,x) if ep[j][0] == par else (x,h)
                            acc += unary[v][x]*lists[j][G.word([G.inv[u],w])]
                        unary[par][h] *= acc
                orbit_weight += prod(sum(unary[v]) for v in roots)
            total += orbit_weight*base_count(canonical,False)
        assert total == base_count({},True)
    return dict(sorted(histogram.items()))


if __name__ == "__main__":
    print("positive surfaces and twisted/quotient Fourier contractions:",surfaces())
    print("isotoped Latin tables, affine-or-anti permutations, pinned sphere:",gauges_and_latin())
    print("raw relabeled tetrahedral CNF counts:",raw_tetrahedron())
    print("restricted-edge orbit algorithms by residual size:",gauge_lists())
