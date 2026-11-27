"""Rational clock Gram with independent path ends, three-connected block and all-cut controls."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product

from oriented_route_tensors import Embedded, angular_half


SPARSE_B = """
1:1 2:1 3:-1 13:1
1:-1 2:1 3:1 4:2 5:-2 7:-2 9:2 10:-2 12:-2 13:-1
1:-1 2:1 4:1 5:-2 6:-1 7:-2 9:2 10:-2 12:-2 13:-1
3:1 4:1 6:1
1:-1 2:1 7:-2 8:-1 9:2 10:-2 12:-2 13:-1
4:1 5:-1 6:-1 8:1
1:-1 2:1 9:1 10:-2 11:-1 12:-2 13:-1
7:1 8:1 9:-1 11:-1
1:1 2:-1 12:2 13:1 14:1
9:-1 10:1 11:1 14:-1
1:1
2:-1 12:1 13:1 14:1
2:1 3:-1 13:1
2:1
3:1
4:1
5:1
6:1
7:1
8:1
9:1
10:1
11:1
12:1
13:1
14:1
"""
Q_DATA = """
400 -280 -215 32 -127 148 -109 -14 -55 -178 -110 -100 65 -245
-280 400 400 -3 88 -299 107 -88 9 128 123 100 0 300
-215 400 500 0 46 -400 76 -204 -26 102 0 150 0 204
32 -3 0 100 100 0 -40 0 37 -15 -29 -17 18 -43
-127 88 46 100 200 0 3 100 73 50 79 -3 -39 70
148 -299 -400 0 0 400 -58 300 -9 -112 123 -121 -3 -88
-109 107 76 -40 3 -58 100 0 0 27 100 0 -38 132
-14 -88 -204 0 100 300 0 400 0 -58 300 -85 -43 110
-55 9 -26 37 73 -9 0 0 100 100 0 -27 -37 0
-178 128 102 -15 50 -112 27 -58 100 200 0 27 -48 100
-110 123 0 -29 79 123 100 300 0 0 400 -69 -29 300
-100 100 150 -17 -3 -121 0 -85 -27 27 -69 100 0 0
65 0 0 18 -39 -3 -38 -43 -37 -48 -29 0 100 0
-245 300 204 -43 70 -88 132 110 0 100 300 0 0 400
"""


def signed_gram():
    Q = [list(map(int,s.split())) for s in Q_DATA.strip().splitlines()]
    assert Q==list(map(list,zip(*Q)))
    A = [row.copy() for row in Q]
    last = 1
    for k in range(len(A)):
        pivot = A[k][k]
        assert pivot>0
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                val = A[i][j]*pivot-A[i][k]*A[k][j]
                A[i][j],rem = divmod(val,last)
                assert rem==0
        last = pivot
    B = []
    for row in SPARSE_B.strip().splitlines():
        B.append({int(i)-1:int(v) for i,v in (e.split(':') for e in row.split())})
    return [[F(sum(x*y*Q[k][l] for k,x in u.items() for l,y in v.items()),600)
             for v in B] for u in B],last


def row_basis(rows):
    pivots = {}
    for row in rows:
        x = {i:F(v) for i,v in row.items() if v}
        while x:
            j = min(x)
            coeff = x[j]
            if j not in pivots:
                pivots[j] = {k:v/coeff for k,v in x.items()}
                break
            for k,v in pivots[j].items():
                updated = x.get(k,0)-coeff*v
                if updated:
                    x[k] = updated
                else:
                    x.pop(k,None)
    return pivots


def nonnegative_support_obstruction(g,paths):
    # Each row of the local six-path table has one positive arrival and a signed departure.
    events = []
    for path in paths:
        row = {}
        for j,v in enumerate(path):
            a = path[j-1] if j else 0
            b = path[j+1] if j+1<len(path) else 1
            arrival,departure = (a,v,int((a,v)==(0,1))), (v,b,0)
            row[v] = (arrival,departure,(-1)**(g.vertex_turn(a,v,b)%2))
        events.append(row)
    dirs = sorted({d for row in events for a,b,_ in row.values() for d in (a,b)})
    n = len(dirs)
    B = [dict((int(i)-1,int(v)) for i,v in (e.split(':') for e in s.split()))
         for s in SPARSE_B.strip().splitlines()]
    assert len(row_basis(B))==14
    relations,local = [],set()
    for v in range(12):
        turns = [row[v] for row in events]
        cols = sorted({dirs.index(d) for a,b,_ in turns for d in (a,b)})
        basis = row_basis([{dirs.index(a):1,dirs.index(b):s} for a,b,s in turns])
        for free in set(cols)-basis.keys():
            z = {free:F(1)}
            for j,r in sorted(basis.items(),reverse=True):
                z[j] = -sum(x*z.get(k,0) for k,x in r.items() if k!=j)
            relations.append(z)
        local.update(combinations(cols,2))
        local.update((c,c) for c in cols)
    assert len(row_basis(relations))==n-14
    assert all(sum(s*B[i].get(k,0) for i,s in z.items())==0 for z in relations for k in range(14))
    used = [{dirs.index(d) for a,b,_ in row.values() for d in (a,b)} for row in events]
    never = {(i,j) for i,j in combinations(range(n),2) if all({i,j}-word for word in used)}
    def form(i,j):
        result = Counter()
        for k,a in B[i].items():
            for l,b in B[j].items():
                result[tuple(sorted((k,l)))] += a*b
        return result
    fixed = [form(i,j) for i,j in local|never]
    O,I = dirs.index((0,1,0)),dirs.index((0,1,1))
    a,b,c = (dirs.index(d) for d in [(8,2,0),(10,4,0),(7,6,0)])
    target = Counter()
    for i,j,factor in [(O,I,1),(O,a,2),(O,b,2),(I,c,-2)]:
        for k,x in form(i,j).items():
            target[k] += factor*x
    assert len(row_basis(fixed))==len(row_basis([*fixed,target]))==96
    # The honest path saturates each needed inequality, separately on every atom.
    for path,row in zip(paths,events):
        signs = {I:1}
        for v in path:
            inc,out,s = row[v]
            signs[dirs.index(out)] = s*signs[dirs.index(inc)]
        assert signs[O]==-1 and signs.get(a,0)>=0 and signs.get(b,0)>=0 and signs.get(c,0)>=0
    return n,len(local),len(never),96


# Positive integer multipliers, indexed by the sorted directions and physical edge order.
DISCRETE_DUAL = {
    "s": """0 8 -1 10; 0 16 1 8; 0 18 1 8; 0 21 1 4; 0 23 1 26; 0 24 -1 10;
1 5 -1 6; 1 7 1 7; 1 9 1 8; 1 11 1 4; 1 15 -1 7; 2 11 1 4;
2 13 -1 4; 2 19 1 1; 2 24 -1 4; 3 7 1 3; 3 12 -1 8; 3 19 -1 8;
3 21 1 4; 3 25 -1 4; 4 20 -1 10; 5 20 1 13; 5 22 -1 3; 5 24 -1 8;
6 11 1 4; 6 16 -1 1; 6 17 1 1; 7 12 1 4; 7 14 1 4; 7 17 -1 13;
8 17 -1 4; 9 14 1 2; 9 15 1 4; 9 17 -1 12; 9 24 1 8; 10 15 -1 4;
11 15 1 4; 12 18 1 4; 12 19 -1 4; 12 21 1 8; 13 16 -1 8; 13 18 -1 16;
13 21 -1 16; 14 20 1 22; 14 21 -1 4; 15 18 1 7; 15 23 1 8; 15 25 1 8;
16 20 -1 2; 16 22 -1 2; 17 23 1 4; 19 24 1 8; 20 23 1 12; 22 23 1 4""",
    "e": """0 8 30; 0 19 10; 0 22 30; 2 23 4; 4 14 16; 5 12 14;
6 17 30; 6 18 24; 6 21 12; 6 24 38; 7 6 6; 7 8 8;
7 17 4; 7 22 8; 9 4 6; 9 22 8; 11 4 8; 11 6 6;
11 8 8; 11 17 2; 13 15 14; 14 19 4; 16 23 4""",
    "ee": """0 3 50; 0 6 4; 1 3 2; 2 5 6; 3 5 2"""
}


def unrestricted_pair_obstruction(g,paths):
    """Verify a nonnegative linear combination using only local tables, with free distant moments."""
    signed = []
    ordinary = []
    for p in paths:
        f = dict(zip(p,p[1:]+p[:1]))
        ordinary.append(set(f.items()))
        value = 1
        signs = {(0,1,1):value}
        for j,v in enumerate(p):
            a = p[j-1] if j else 0
            value *= (-1)**(g.vertex_turn(a,v,f[v])%2)
            signs[v,f[v],0] = value
        signed.append(signs)
    directions = sorted(set.union(*ordinary))
    arcs = sorted(set().union(*signed))
    constant = ('z',0,0)
    def make_basis(samples,labels,sites):
        local,relations = set(),[]
        def kernel(rows,columns):
            pivots = row_basis(rows)
            for free in set(columns)-pivots.keys():
                z = {free:F(1)}
                for j,r in sorted(pivots.items(),reverse=True):
                    z[j] = -sum(t*z.get(k,0) for k,t in r.items() if k!=j)
                yield z
        for v in range(12):
            cols = [j for j,d in enumerate(labels) if v in sites(d)]
            local.update(combinations(cols,2))
            local.update((j,j) for j in cols)
            rows = [{j:row.get(labels[j],0) for j in cols} for row in samples]
            relations.extend(kernel(rows,cols))
        basis = list(kernel(relations,range(len(labels))))
        return [{k:r[j] for k,r in enumerate(basis) if r.get(j)} for j in range(len(labels))],local
    urows = [{d:1 for d in w} for w in ordinary]
    U,known_u = make_basis(urows,directions,lambda d:d)
    def sites(d):
        if d[:2] == (0,1):
            return (d[2],)
        return d[:2]
    S,known_s = make_basis(signed,arcs,sites)
    def form(kind,i,j):
        matrix = U if kind=='u' else S
        row = Counter()
        for k,a in matrix[i].items():
            for l,b in matrix[j].items():
                row[kind,min(k,l),max(k,l)] += a*b
        return row
    def add(row,term,scale=1):
        for k,x in term.items():
            row[k] += scale*x
    equations = []
    for kind,rows,labels,positions in [('u',urows,directions,known_u),('s',signed,arcs,known_s)]:
        for i,j in positions:
            row = form(kind,i,j)
            row[constant] -= sum(F(r.get(labels[i],0)*r.get(labels[j],0),6) for r in rows)
            equations.append(row)
    occupancy = [F(sum(d in w for w in ordinary),6) for d in directions]
    edge_dirs = [[directions.index(d) for d in ((u,v),(v,u)) if d in directions] for u,v in g.edges]
    O,I = arcs.index((0,1,0)),arcs.index((0,1,1))
    residual = Counter({constant:2})
    add(residual,form('s',O,I),8)
    counts = []
    for kind,entries in DISCRETE_DUAL.items():
        ids = [list(map(int,row.split())) for row in entries.split(';')]
        counts.append(len(ids))
        for operands in ids:
            *args,mult = operands
            assert mult>0
            if kind=='s':
                i,j,sign = args
                row = form('u',directions.index(arcs[i][:2]),directions.index(arcs[j][:2]))
                add(row,form('s',i,j),sign)
            elif kind=='e':
                e,i = args
                row = Counter({constant:occupancy[i]})
                for j in edge_dirs[e]:
                    add(row,form('u',i,j),-1)
            else:
                e,f = args
                row = Counter({constant:1-sum(occupancy[i] for i in edge_dirs[e]+edge_dirs[f])})
                for i,j in product(edge_dirs[e],edge_dirs[f]):
                    add(row,form('u',i,j))
            add(residual,row,mult)
    assert len(row_basis(equations))==len(row_basis(equations+[residual]))
    return tuple(counts)


def prism():
    inner = [(4,0),(2,3),(-2,3),(-4,0),(-2,-3),(2,-3)]
    return Embedded([(3*x,3*y) for x,y in inner],inner)


def spanning_paths(nb,start,end):
    stack = [([start],set(nb)-{start})]
    while stack:
        path,unseen = stack.pop()
        at = path[-1]
        if at==end:
            if not unseen:
                yield path
            continue
        for v in nb[at]&unseen:
            stack.append((path+[v],unseen-{v}))


def reset_check(g):
    nb = {i:set(row) for i,row in enumerate(g.neighbors)}
    paths = list(spanning_paths(nb,1,0))
    assert len(paths)==6
    words = [{a:b for a,b in zip(p,p[1:]+p[:1])} for p in paths]
    def directed(a,b,arrival,reverse):
        if reverse:
            a,b,arrival = b,a,not arrival
        return (a,b,int(arrival and (a,b)==(0,1)))
    dirs = sorted({directed(a,b,arr,False) for f in words for a,b in f.items() for arr in (0,1)})
    gram,det = signed_gram()
    assert len(dirs)==len(gram)==26
    c,d = [i for i,e in enumerate(dirs) if e[:2]==(0,1)]
    assert gram[c][c]==gram[d][d]==1 and gram[c][d]==0
    # The relaxation in the theorem only requires nonnegative physical vertex tables.
    far = gram[dirs.index((1,2,0))][dirs.index((3,9,0))]
    ordinary = F(sum(f[1]==2 and f[3]==9 for f in words),6)
    assert ordinary==F(1,6) and far==-F(89,300) and (ordinary+far)/4==-F(13,400)
    checks = 0
    for reverse in (False,True):
        ws = [{b:a for a,b in f.items()} for f in words] if reverse else words
        for v,adj in nb.items():
            truth = Counter()
            ports = sorted(adj)
            for f in ws:
                u, = [u for u,w in f.items() if w==v]
                w = f[v]
                flip = g.vertex_turn(u,v,w)%2
                for bit in (0,1):
                    labels = [0]*3
                    labels[ports.index(u)] = 1+bit
                    labels[ports.index(w)] = 3+(bit^flip)
                    truth[tuple(labels)] += F(1,12)
            indicators = {}
            for i,u in enumerate(ports):
                for symbol in range(5):
                    if not symbol:
                        base = [F(f[u]!=v and f[v]!=u) for f in ws]
                        indicators[i,symbol] = base,0,F(0)
                    else:
                        arrive = symbol<=2
                        a,b = (u,v) if arrive else (v,u)
                        key = directed(a,b,arrive,reverse)
                        base = [F(int(f[a]==b),2) for f in ws]
                        phase = -1 if reverse and angular_half(g.dirs[key[:2]][0]) else 1
                        coeff = F(phase if symbol%2 else -phase,2)
                        indicators[i,symbol] = (base,dirs.index(key),coeff) if key in dirs else (base,0,0)
            for (i,a),(j,b) in product(indicators,repeat=2):
                p,k,x = indicators[i,a]
                q,l,y = indicators[j,b]
                entry = sum(m*n for m,n in zip(p,q))/6+x*y*gram[k][l]
                expected = sum(t for word,t in truth.items() if (word[i],word[j])==(a,b))
                assert entry==expected
                checks += 1
    tested = 0
    for mask in range(1,1<<11):
        S = {v for v in range(12) if mask>>v&1}
        crosses = sum((a in S)!=(b in S) for p in paths for a,b in zip(p,p[1:]))
        assert crosses >= 6*(2-int((1 in S)!=(0 in S)))
        tested += 1
    return paths,det,checks,tested


def tapped_path(path,z,neighbors):
    idx = path.index(z)
    a,b = (neighbors.index(path[k]) for k in (idx-1,idx+1))
    ports = (1,2,4)
    cube = {u:{u^(1<<j) for j in range(3)}-{0} for u in range(1,8)}
    def tap_segment():
        for p in spanning_paths(cube,ports[a],ports[b]):
            for i,(u,v) in enumerate(zip(p,p[1:])):
                if {u,v}=={1,3}:
                    return p[:i+1]+[8]+p[i+1:]
        raise AssertionError("no tapped spanning path")
    return ([(v,0) for v in path[:idx]]+[(z,k) for k in tap_segment()]
            +[(v,0) for v in path[idx+1:]])


def block_paths(reset):
    cube = {u:{u^(1<<j) for j in range(3)}-{0} for u in range(1,8)}
    table = {}
    for a,b in combinations((1,2,4),2):
        outer = next(p for p in spanning_paths(cube,a,b) if any({x,y}=={1,3} for x,y in zip(p,p[1:])))
        host = tapped_path(outer,7,[3,5,6])
        i = next(i for i,(x,y) in enumerate(zip(host,host[1:])) if {x,y}=={(1,0),(3,0)})
        core = [(0,v,k) for v,k in host]
        paths = []
        for p in reset:
            inner = [(1,v,k) for v,k in tapped_path(p,3,[2,4,9])]
            if core[i]==(0,1,0):
                inner.reverse()  # attach host 1 to reset 0 and host 3 to reset 1
            full = core[:i+1]+inner+core[i+1:]
            assert len(set(full))==len(full)==33
            paths.append(full)
        table[a,b] = paths
    return table


def physical_block(g):
    nb = defaultdict(set)
    def add(a,b):
        nb[a].add(b)
        nb[b].add(a)
    for part,z,neighbors,graph in [
            (0,7,[3,5,6],{v:{v^(1<<j) for j in range(3)} for v in range(8)}),
            (1,3,[2,4,9],dict(enumerate(g.neighbors)))]:
        def port(v,u):
            return (part,z,(1,2,4)[neighbors.index(u)]) if v==z else (part,v,0)
        skipped = {1,3} if part==0 else {0,1}
        for v,row in graph.items():
            for u in row:
                if v<u and {v,u}!=skipped:
                    add(port(v,u),port(u,v))
        for a in range(1,8):
            for j in range(3):
                b = a^(1<<j)
                if a<b:
                    if {a,b}=={1,3}:
                        add((part,z,1),(part,z,8))
                        add((part,z,8),(part,z,3))
                    else:
                        add((part,z,a),(part,z,b))
    add((0,1,0),(1,0,0))
    add((0,3,0),(1,1,0))
    add((0,7,8),(1,3,8))
    assert len(nb)==34 and all(len(row)==3 for row in nb.values())
    for i,j in combinations(nb,2):
        left = set(nb)-{i,j}
        q = [left.pop()]
        for v in q:
            new = left & nb[v]
            left.difference_update(new)
            q.extend(new)
        assert not left
    return nb


def all_cut_control(table,block):
    mark = frozenset(((0,1,0),(1,0,0)))
    for paths in table.values():
        for path in paths:
            assert all(b in block[a] for a,b in zip(path,path[1:]))
            assert any(frozenset((a,b))==mark for a,b in zip(path,path[1:]))
    # The cube's three coordinate color factors consist of two disjoint squares apiece.
    # Sum six underlying path choices for each retained color pair. Capacity is scaled by 18.
    cap = Counter()
    def add(a,b,weight):
        cap[tuple(sorted((a,b)))] += weight
    for pair,paths in table.items():
        for site in range(8):
            for path in paths:
                for u,v in zip(path,path[1:]):
                    add((site,u),(site,v),1)
            for j in pair:
                other = site^j
                if site<other:
                    u = (0,j,0)
                    add((site,u),(other,u),6)
    adj = defaultdict(dict)
    for (a,b),val in cap.items():
        adj[a][b] = adj[b][a] = val
    assert len(adj)==264 and all(sum(row.values())==36 for row in adj.values())
    assert all(sum(w for (u,v),w in cap.items() if (u[0]==site)!=(v[0]==site))==36 for site in range(8))
    root = min(adj)
    # A flow of 36 to each other site certifies all subtour cuts at once.
    for sink in set(adj)-{root}:
        residual = {u:row.copy() for u,row in adj.items()}
        flow = 0
        while flow<36:
            parent = {root:None}
            queue = deque([root])
            while queue and sink not in parent:
                u = queue.popleft()
                for v,w in residual[u].items():
                    if w and v not in parent:
                        parent[v] = u
                        queue.append(v)
            assert sink in parent
            path = []
            v = sink
            while v!=root:
                u = parent[v]
                path.append((u,v))
                v = u
            delta = min(residual[u][v] for u,v in path)
            for u,v in path:
                residual[u][v] -= delta
                residual[v][u] += delta
            flow += delta
    return len(adj)-1


if __name__=="__main__":
    g = prism()
    paths,det,checks,cuts = reset_check(g)
    print("prism paths, determinant of positive-definite Q, exact moments in both directions, local cuts",
          len(paths),det,checks,cuts)
    print("all-pair obstruction: directions, fixed local pairs, incompatible pairs, equation rank",
          nonnegative_support_obstruction(g,paths))
    print("free distant-direction moment bound -1/4, positive dual terms by type",
          unrestricted_pair_obstruction(g,paths))
    table = block_paths(paths)
    block = physical_block(g)
    print("block sites, capped graph deletion pairs, actual crossing paths, rooted all-cut flows on padded cube",
          33,561,sum(map(len,table.values())),all_cut_control(table,block))
