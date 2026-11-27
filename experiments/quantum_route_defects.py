"""Check reachable seams, Hamilton-path rotations, and local physical clock defects."""

from collections import Counter
from itertools import combinations, permutations, product
from math import cos,pi,sin

from oriented_route_tensors import Embedded, wrap


def prism(n):
    inner = [(round(1000*cos(2*pi*j/n)),round(1000*sin(2*pi*j/n))) for j in range(n)]
    return Embedded([(2*x,2*y) for x,y in inner],inner)


def seam_cycle(n,j):
    # Follow the upper rim in increasing order, then return along the lower rim.
    return (tuple((j+1+t)%n for t in range(n))+
            tuple(n+(j-t)%n for t in range(n)))


def edge_set(p):
    return frozenset(tuple(sorted((a,b))) for a,b in zip(p,p[1:]+p[:1]))


def roots(p):
    for i in range(len(p)):
        word = p[i:]+p[:i]
        yield word
        yield (word[0],*word[:0:-1])


def moves(g,p):
    for v in g.neighbors[p[-1]]:
        if v not in (p[0],p[-2]):
            i = p.index(v)
            yield p[:i+1]+p[:i:-1]


def excursion(g,start):
    word,previous = start,None
    while True:
        new, = [p for p in moves(g,word) if p!=previous]
        yield new
        previous,word = word,new
        if word[0] in g.neighbors[word[-1]]:
            return


def explicit_rim_moves(n,j):
    # Stick A0 -> A1; j is the smaller, odd-indexed seam in this pair.
    def L(k):
        return k if k%2==0 else n+k
    def other(v):
        return (v+n)%(2*n)
    if j==n-2:
        return [(n-1,n-2,2*n-2),(2*n-2,2*n-1,n)]
    down = [(L(k),other(L(k)),other(L(k))-1)
            for k in range(n-1,j+1,-1)]
    center = [(j+1,j,n+j),(n+j,n+j+1,n+j+2)]
    up = [(L(k),L(k)+1,other(L(k)+1)) for k in range(j+2,n-1)]
    return down+center+up


def arc_bend(g,u,v):
    dirs = g.dirs[u,v]
    return sum(wrap(a,b) for a,b in zip(dirs,dirs[1:]))%2


def path_word(g,p,anchor):
    state = {}
    bit = 0
    for j,(u,v) in enumerate(zip(p,p[1:])):
        e = tuple(sorted((u,v)))
        state[e] = (u,bit)
        bit ^= arc_bend(g,u,v)^int(e==anchor)
        if j+2<len(p):
            bit ^= g.vertex_turn(u,v,p[j+2])%2
    return state


def defects(g,state,anchor):
    errors = 0
    for v,nb in enumerate(g.neighbors):
        inc,out = [],[]
        for w in nb:
            e = tuple(sorted((v,w)))
            if e in state:
                u,b = state[e]
                if u==v:
                    out.append((w,b))
                else:
                    inc.append((w,b^arc_bend(g,w,v)^int(e==anchor)))
        if len(inc)!=1 or len(out)!=1:
            errors += 1
        else:
            (u,a),(w,b) = inc[0],out[0]
            errors += (a^b)!=(g.vertex_turn(u,v,w)%2)
    return errors


def physical_rotation(g,p,q):
    anchor = tuple(sorted(p[:2]))
    current = path_word(g,p,anchor)
    final = path_word(g,q,anchor)
    assert defects(g,current,anchor)==defects(g,final,anchor)==2
    i = next(i-1 for i in range(len(p)) if p[i]!=q[i])
    current.pop(tuple(sorted((p[i],p[i+1]))))
    maximum = defects(g,current,anchor)
    for a,b in zip(p[i+1:],p[i+2:]):
        e = tuple(sorted((a,b)))
        current[e] = final[e]
        maximum = max(maximum,defects(g,current,anchor))
    e = tuple(sorted((p[i],p[-1])))
    current[e] = final[e]
    assert current==final and maximum<=5
    return maximum


def near_seam_clock(g,n,j):
    a,b = seam_cycle(n,j),seam_cycle(n,(j+1)%n)
    # Use a common outer anchor well outside the changed three columns.
    f = ((j+3)%n,(j+4)%n)
    def word(p):
        s = p.index(f[0])
        p = p[s:]+p[:s]
        assert p[:2]==f
        st = path_word(g,(*p,p[0]),tuple(sorted(f)))
        assert defects(g,st,tuple(sorted(f)))==0
        return st
    x,y = word(a),word(b)
    changed = {e for e in x.keys()|y.keys() if x.get(e)!=y.get(e)}
    footprint = {(j+h)%n + r*n for h in range(3) for r in (0,1)}
    assert all(set(e)<=footprint for e in changed)
    return len(changed)


def verify(n,physical=False):
    g = prism(n)
    words = [seam_cycle(n,j) for j in range(n)]
    names = {edge_set(p):j for j,p in enumerate(words)}
    tests = peak = checked_moves = 0
    for j,p in enumerate(words):
        destinations = Counter()
        for w in roots(p):
            moves_seen = []
            current = w
            for q in excursion(g,w):
                i = next(i-1 for i in range(len(w)) if current[i]!=q[i])
                moves_seen.append((current[-1],current[i],q[-1]))
                if physical:
                    peak = max(peak,physical_rotation(g,current,q))
                    checked_moves += 1
                current = q
            dest = names[edge_set(current)]
            destinations[dest] += 1
            if w[:2]==(0,1) and j%2:
                assert moves_seen==explicit_rim_moves(n,j)
            tests += 1
        assert destinations==Counter({(j-1)%n:2*n,(j+1)%n:2*n})
    changes = {near_seam_clock(g,n,j) for j in range(n)} if n>=5 else set()
    return tests,checked_moves,peak,changes


def vertex_table_check():
    count = 0
    ordered = list(permutations(range(3),2))
    for flips in product(range(2),repeat=6):
        table = set()
        for (a,b),flip in zip(ordered,flips):
            for k in range(2):
                t = [0,0,0]
                t[a],t[b] = 1+k,3+(k^flip)
                table.add(tuple(t))
        for a,b in combinations(table,2):
            assert all(row in (a,b) for row in product(*zip(a,b)) if row in table)
            count += 1
    return count


def serpent(r):
    red = [i*r+j for i in range(r) for j in (range(r) if i%2==0 else reversed(range(r)))]
    blue = [i*r+j for j in range(r) for i in (range(r) if j%2==0 else reversed(range(r)))]
    # Type 3 edges point forward in red and backwards in blue.
    E = [(2*i,2*i+1,3) for i in range(r*r)]
    for p,b in ((red,1),(blue,0)):
        E.extend((2*a+b,2*c+1-b,1 if b else 2) for a,c in zip(p,p[1:]+p[:1]))
    return E


def tour(edges,kind):
    d = {b if kind==2 and t==3 else a:a if kind==2 and t==3 else b
         for a,b,t in edges if kind&t}
    seen = []
    v = min(d)
    while v not in seen:
        seen.append(v)
        v = d[v]
    assert v==seen[0] and set(seen)==set(d)=={x for a,b,t in edges for x in (a,b)}
    return seen


def two_cut(E):
    adj = {}
    for i,(u,v,t) in enumerate(E):
        adj.setdefault(u,[]).append((v,i))
        adj.setdefault(v,[]).append((u,i))
    # Every two-edge cut must be traversed by both Hamilton cycles.
    for a,b in combinations([i for i,e in enumerate(E) if e[2]==3],2):
        left = set(adj)
        q = [left.pop()]
        for v in q:
            for w,i in adj[v]:
                if i not in (a,b) and w in left:
                    left.remove(w)
                    q.append(w)
        if left:
            return left,set(q),(a,b)
    return None


def forest_core(r):
    E = serpent(r)
    inner = {(i*r+j) for i in range(1,r-1) for j in range(1,r-1)}
    while True:
        tour(E,1)
        tour(E,2)
        pair = two_cut(E)
        if pair is None:
            break
        left,right,ids = pair
        keep = max((left,right),key=len)
        outgoing, = [a for i in ids for a,b,t in (E[i],) if a in keep]
        incoming, = [b for i in ids for a,b,t in (E[i],) if b in keep]
        E = [(a,b,t) for a,b,t in E if a in keep and b in keep]+[(outgoing,incoming,3)]
    simple = {tuple(sorted((a,b))) for a,b,t in E}
    assert len(simple)==len(E)
    # In these finite controls the central grid remains explicitly as crossing pairs.
    pairs = {tuple(sorted((a//2,b//2))) for a,b,t in E if t!=3}
    for cell in inner:
        assert (2*cell,2*cell+1) in simple
        for step in (1,r):
            if cell+step in inner:
                assert (cell,cell+step) in pairs
    return len(tour(E,1)),r-2


if __name__=="__main__":
    print("local two-word interpolation pairs",vertex_table_check())
    for r in (4,6,8):
        print("serpentine size, simple cubic core vertices, verified inner grid side",r,*forest_core(r))
    for n in [3,5,7,9,11,15,21,31]:
        print("odd prism, anchored starts, physical rotations tested, peak failed sites, adjacent label changes",
              n,*verify(n,physical=n<=9))
