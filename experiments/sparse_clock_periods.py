"""Construct and check clock phases by enumerating bounded dual charges and periods."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def cycles(n, arcs):
    parent = list(range(n))
    tree = [[] for _ in range(n)]
    chords = []
    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for e,(u,v) in enumerate(arcs):
        a,b = root(u),root(v)
        if a==b:
            chords.append(e)
        else:
            parent[a] = b
            tree[u].append((v,e,1))
            tree[v].append((u,e,-1))
    assert len(chords)==len(arcs)-n+1
    rows = []
    for e in chords:
        u,v = arcs[e]
        stack = [(v,-1,[])]
        while stack:
            x,prev,path = stack.pop()
            if x==u:
                row = [0]*len(arcs)
                row[e] = 1
                for j,sgn in path:
                    row[j] = sgn
                rows.append(row)
                break
            stack.extend((y,x,path+[(j,sgn)]) for y,j,sgn in tree[x] if y!=prev)
    return chords,rows


def rank3(rows):
    piv = {}
    for row in rows:
        v = [x%3 for x in row]
        for j in sorted(piv):
            if v[j]:
                a = v[j]
                v = [(x-a*y)%3 for x,y in zip(v,piv[j])]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            piv[j] = [x*v[j]%3 for x in v]
    return len(piv)


def inverse(matrix):
    n = len(matrix)
    rows = [[Fraction(x) for x in row]+[Fraction(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        k = next(i for i in range(j,n) if rows[i][j])
        rows[j],rows[k] = rows[k],rows[j]
        q = rows[j][j]
        rows[j] = [x/q for x in rows[j]]
        for i in range(n):
            if i!=j:
                q = rows[i][j]
                rows[i] = [x-q*y for x,y in zip(rows[i],rows[j])]
    return [row[n:] for row in rows]


def integrator(n,arcs,offset,marked=None):
    edges = []
    for e,(u,v) in enumerate(arcs):
        edges.extend(((u,v,1-offset[e]),(v,u,offset[e]-int(marked==e))))
    y = [0]*n
    for _ in range(n):
        updated = False
        for u,v,w in edges:
            if y[v] > y[u]+w:
                y[v] = y[u]+w
                updated = True
        if not updated:
            z = [y[v]-y[u]+off for (u,v),off in zip(arcs,offset)]
            assert all(x in (0,1) for x in z)
            return tuple((x-y[0])%3 for x in y)
    return None


def face_rows(arcs,faces):
    by_edge = {frozenset((u,v)):(i,u,v) for i,(u,v) in enumerate(arcs)}
    rows = []
    for face in faces:
        row = [0]*len(arcs)
        for a,b in zip(face,face[1:]+face[:1]):
            i,u,v = by_edge[frozenset((a,b))]
            row[i] += 1 if (u,v)==(a,b) else -1
        rows.append(row)
    assert all(sum(r[i] for r in rows)==0 for i in range(len(arcs)))
    return rows


def seek(n,arcs,faces):
    chords,fundamental = cycles(n,arcs)
    face = face_rows(arcs,faces)
    out = [j for j,row in enumerate(face) if sum(x>0 for x in row)>=3]
    ins = [j for j,row in enumerate(face) if sum(x<0 for x in row)>=3]
    if len(ins)<len(out):
        face = [[-x for x in row] for row in face]
        out,ins = ins,out
    d = len(chords)
    basis = []
    selected = []
    for i,row in enumerate(face):
        coords = [row[e] for e in chords]
        assert row == [sum(c*z[j] for c,z in zip(coords,fundamental)) for j in range(len(arcs))]
        if rank3(basis+[coords])>len(basis):
            basis.append(coords)
            selected.append(i)
    extra = []
    for j in range(d):
        unit = [int(i==j) for i in range(d)]
        if rank3(basis+[unit])>len(basis):
            basis.append(unit)
            extra.append(j)
    inv = inverse(basis)
    budget = 2*(max(len(out)-1,0)+len(extra))+1
    for h in range(budget+1):
        for positive in combinations_with_replacement(out,h):
            for negative in combinations_with_replacement(ins,h):
                if set(positive)&set(negative):
                    continue
                q = [positive.count(i)-negative.count(i) for i in range(len(faces))]
                if any(3*x>sum(v>0 for v in row) or -3*x>sum(v<0 for v in row) for x,row in zip(q,face)):
                    continue
                ranges = [range(-(sum(x<0 for x in fundamental[j])//3),sum(x>0 for x in fundamental[j])//3+1)
                          for j in extra]
                for periods in product(*ranges):
                    rhs = [q[i] for i in selected]+list(periods)
                    p = [sum(x*y for x,y in zip(row,rhs)) for row in inv]
                    if any(x.denominator!=1 for x in p):
                        continue
                    p = list(map(int,p))
                    if any(sum(row[c]*t for c,t in zip(chords,p))!=value for row,value in zip(face,q)):
                        continue
                    off = [0]*len(arcs)
                    for c,t in zip(chords,p):
                        off[c] = 3*t
                    for mark in ([None] if h else range(len(arcs))):
                        y = integrator(n,arcs,off,mark)
                        if y is not None:
                            assert any(y) and all((y[v]-y[u])%3 in (0,1) for u,v in arcs)
                            return y
    return None


def brute(n,arcs):
    return next(((0,)+tail for tail in product(range(3),repeat=n-1)
                 if any(tail) and all((((0,)+tail)[v]-((0,)+tail)[u])%3 in (0,1) for u,v in arcs)),None)


def surface_checks():
    tetra = [(0,2,1),(0,1,3),(1,2,3),(2,0,3)]
    edges = list(combinations(range(4),2))
    pos = 0
    for mask in range(64):
        arcs = [pair[::-1] if mask>>i&1 else pair for i,pair in enumerate(edges)]
        witness = seek(4,arcs,tetra)
        assert bool(witness)==bool(brute(4,arcs))
        pos += bool(witness)
    ring = (0,2,1,3)
    pyramid = [ring]+[(v,u,4) for u,v in zip(ring,ring[1:]+ring[:1])]
    edges = [(i,(i+j)%5) for i in range(5) for j in (1,2) if (i,(i+j)%5) not in ((0,1),(2,3))]
    rigid = 0
    for mask in range(256):
        arcs = [pair[::-1] if mask>>i&1 else pair for i,pair in enumerate(edges)]
        witness = seek(5,arcs,pyramid)
        assert bool(witness)==bool(brute(5,arcs))
        rigid += witness is None
    assert rigid>0
    side = 3
    ix = lambda x,y:(x%side)*side+(y%side)
    torus = [(ix(x,y),ix(x+1,y),ix(x+1,y+1),ix(x,y+1)) for x,y in product(range(side),repeat=2)]
    arcs = [(ix(x,y),v) for x,y in product(range(side),repeat=2)
            for v in (ix(x+1,y),ix(x,y+1))]
    tested = 0
    for reverse in ((),(0,),(1,6),(0,3,6)):
        use = [p[::-1] if i in reverse else p for i,p in enumerate(arcs)]
        assert bool(seek(9,use,torus))==bool(brute(9,use))
        tested += 1
    return pos,rigid,tested


def tight_packets():
    arcs = [(0,0)]*3
    for k in range(1,9):
        k_sinks = 2*k-1
        assert len(arcs)==6*k-3
        selected = 0
        for mask in range(1 << k_sinks):
            sums = [0]*k
            for u,v in arcs:
                sums[u] += mask>>v&1
            if all(x%3==0 for x in sums):
                assert mask in (0,(1<<k_sinks)-1)
                selected += 1
        assert selected==2
        u,v = arcs.pop(0)
        arcs += [(k,v),(u,k_sinks),(u,k_sinks),(k,k_sinks),(u,k_sinks+1),(u,k_sinks+1),(k,k_sinks+1)]
    return 8


def signed(n,arcs):
    total = 0
    for tail in product(range(3),repeat=n-1):
        y = (0,)+tail
        values = [(y[v]-y[u])%3 for u,v in arcs]
        if 2 not in values:
            total += (-1)**sum(values)
    return total%3


def decompletion():
    # Octahedron K_{2,2,2}, expand vertex 0 into the clique 5,6,7,8.
    ext = [(i,j) for i,j in combinations(range(5),2) if (i+1)//2!=(j+1)//2]
    # Exterior vertices represent 1,2,3,4,5; the four neighbors of 0 represent 2,3,4,5.
    full = ext+list(combinations(range(5,9),2))+list(zip(range(1,5),range(5,9)))
    assert all(sum(i in e for e in full)==4 for i in range(9))
    for removed in range(9):
        vertices = [v for v in range(9) if v!=removed]
        edges = [(vertices.index(u),vertices.index(v)) for u,v in full if removed not in (u,v)]
        assert len(edges)==14 and signed(8,edges)==0
        if removed>=5:
            assert any(all(col[u]!=col[v] for u,v in edges) for col in product(range(3),repeat=8))
    return 9


if __name__=='__main__':
    print('tetrahedron positives, square-pyramid rigid orientations, torus controls:',surface_checks())
    print('sharp primitive charge families:',tight_packets(), 'zero-permanent decompletions:',decompletion())
