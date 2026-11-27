"""Exact disjoint Tutte matching unions, forest probabilities and dual route decoding."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product

from selecting_planar_route_cuts import Triangulation


def bipyramid(n):
    return Triangulation([(k,i,(i+1)%n) for k in (n,n+1) for i in range(n)])


def refine(g):
    midpoint = {e:g.n+i for i,e in enumerate(sorted(g.incident))}
    faces = []
    for a,b,c in g.faces:
        i,j,k = [midpoint[tuple(sorted(e))] for e in [(a,b),(b,c),(c,a)]]
        faces.extend([(a,i,k),(b,j,i),(c,k,j),(i,j,k)])
    return Triangulation(faces)


def oriented_faces(g, root):
    order = {root:tuple(g.faces[root])}
    black = {root:True}
    queue = [root]
    for i in queue:
        triangle = order[i]
        for v,w in zip(triangle,triangle[1:]+triangle[:1]):
            a,b = g.incident[tuple(sorted((v,w)))]
            j = b if a==i else a
            if j not in order:
                z, = set(g.faces[j])-{v,w}
                order[j] = (w,v,z)
                black[j] = not black[i]
                queue.append(j)
            assert black[i] != black[j]
    return {i:order[i] for i in sorted(black) if black[i] and i!=root}


def all_thirds(g,root):
    triangles = list(oriented_faces(g,root).values())
    need = Counter(v for t in triangles for v in t)
    for v in set(range(g.n))-set(g.faces[root]):
        need[v] -= 2
    def visit(indices, d):
        if not indices:
            yield tuple(d)
            return
        i = min(indices,key=lambda j:sum(need[v]>0 for v in triangles[j]))
        for v in triangles[i]:
            if need[v]:
                need[v] -= 1
                d[i] = v
                yield from visit(indices-{i},d)
                need[v] += 1
    yield from visit(set(range(len(triangles))),[None]*len(triangles))


def cycles(triangles,third):
    adj = defaultdict(list)
    for j,(t,w) in enumerate(zip(triangles,third)):
        u,v = set(t)-{w}
        adj[u].append((v,j))
        adj[v].append((u,j))
    assert all(len(row)==2 for row in adj.values())
    result = []
    while adj:
        v = min(adj)
        previous = None
        arc = []
        while v in adj:
            w,j = next((w,j) for w,j in sorted(adj.pop(v)) if w!=previous)
            arc.append((v,w,j))
            previous,v = v,w
        sign = sum(1 if triangles[j][(triangles[j].index(u)+1)%3]==v else -1 for u,v,j in arc)
        assert abs(sign)==3
        if sign==3:
            arc = [(v,u,j) for u,v,j in reversed(arc)]
        result.append(arc)
    return result


def successors(cs,third,flips):
    return {arc[bit]:third[arc[2]] for c,bit in zip(cs,flips) for arc in c}


def find_cycle(f):
    seen = set()
    for v in f:
        path = {}
        while v in f and v not in seen:
            seen.add(v)
            path[v] = len(path)
            v = f[v]
        if v in path:
            return tuple(path)[path[v]:]
    return ()


def determinant(A):
    A = [[F(x) for x in row] for row in A]
    ans = F(1)
    for i,row in enumerate(A):
        j = next((j for j in range(i,len(A)) if A[j][i]),None)
        if j is None:
            return F(0)
        if i!=j:
            A[i],A[j] = A[j],A[i]
            ans = -ans
        v = A[i][i]
        ans *= v
        for k in range(i+1,len(A)):
            multiple = A[k][i]/v
            if multiple:
                for l in range(i+1,len(A)):
                    A[k][l] -= multiple*A[i][l]
    return ans


def averaged(family):
    keys = sorted(family[0][0])
    return determinant([[F(v==w)-sum(p*int(f[v]==w) for f,p in family) for w in keys] for v in keys])


def decode(g,root,face_ids,triangles,cs,flips,root_edge):
    # The partner s(t) is the other endpoint of D, opposite the chosen Q tail.
    partner = {j:e[1-bit] for c,bit in zip(cs,flips) for e in c for j in (e[2],)}
    def across(face,edge):
        i,j = g.incident[edge]
        return j if i==face else i
    tree = defaultdict(list)
    for j,t in enumerate(triangles):
        s = partner[j]
        first,second = [tuple(sorted((s,v))) for v in t if v!=s]
        a,b = across(face_ids[j],first),across(face_ids[j],second)
        tree[a].append((b,second))
        tree[b].append((a,first))
    y0 = across(root,root_edge)
    selected = {root_edge}
    queue = [y0]
    seen = {y0}
    for y in queue:
        for other,edge in tree[y]:
            if other not in seen:
                selected.add(edge)
                seen.add(other)
                queue.append(other)
    assert len(seen)==len(triangles)+1==len(selected)
    route = defaultdict(list)
    for edge,(a,b) in g.incident.items():
        if edge not in selected:
            route[a].append(b)
            route[b].append(a)
    assert all(len(route[v])==2 for v in range(len(g.faces)))
    word = []
    at,prev = root,None
    for _ in g.faces:
        assert at not in word
        word.append(at)
        nxt = next(w for w in route[at] if w!=prev)
        prev,at = at,nxt
    assert at==root and len(set(word))==len(g.faces)
    return word


BAD = (8,6,11,10,14,2,13,16,12,15,10,15,9,17,7)
GOOD = (11,8,6)+BAD[3:]


def test_unions(g,root,thirds):
    oriented = oriented_faces(g,root)
    triangles = list(oriented.values())
    outcomes = []
    for d in thirds:
        cs = cycles(triangles,d)
        family = []
        words = 0
        for flips in product(range(2),repeat=len(cs)):
            f = successors(cs,d,flips)
            good = not find_cycle(f)
            if good:
                for edge in combinations(sorted(g.faces[root]),2):
                    decode(g,root,list(oriented),triangles,cs,flips,edge)
                    words += 1
            family.append((f,F(1,2**len(cs))))
        prob = sum(p for f,p in family if not find_cycle(f))
        outcomes.append((prob,averaged(family),words))
        # A deterministic word's rooted determinant gives its exact indicator.
        assert all(averaged([(f,1)])==int(not find_cycle(f)) for f,_ in family)
    return outcomes


def abstract_control():
    # A shared parameter changes two successor rows by a common row vector.
    a,b = {0:1,1:2},{0:2,1:1}
    for p in [F(1,7),F(1,2),F(5,6)]:
        fam = [(a,p),(b,1-p)]
        assert averaged(fam)==p
    return 3


def spoke_weights(g,root):
    oriented = oriented_faces(g,root)
    oriented[root] = tuple(g.faces[root])
    dual = defaultdict(list)
    weights = {}
    for face,t in oriented.items():
        for i,v in enumerate(t):
            near = []
            for w in (t[i-1],t[(i+1)%3]):
                other, = set(g.incident[tuple(sorted((v,w)))])-{face}
                near.append(other)
            right,left = near
            spoke = face,v
            weights[spoke] = 0
            dual[right].append((left,spoke,1))
            dual[left].append((right,spoke,-1))
    outer, = set(g.incident[tuple(sorted(g.faces[root][:2]))])-{root}
    parent = {outer:None}
    order = [outer]
    for u in order:
        for v,spoke,sign in dual[u]:
            if v not in parent:
                parent[v] = u,spoke,sign
                order.append(v)
    size = Counter({w:1 for w in order})
    for v in reversed(order[1:]):
        u,spoke,sign = parent[v]
        weights[spoke] = sign*size[v]
        size[u] += size[v]
    return weights


def all_partner_control(g,root):
    weights = spoke_weights(g,root)
    indexed = oriented_faces(g,root)
    tri = list(indexed.values())
    kinds = defaultdict(list)
    score = {}
    pairs = 0
    for d in all_thirds(g,root):
        cs = cycles(tri,d)
        values = []
        for bits in product(range(2),repeat=len(cs)):
            s = [None]*len(tri)
            for c,b in zip(cs,bits):
                for u,v,j in c:
                    s[j] = u if b else v
            s = tuple(s)
            kinds[s].append(not any(bits))
            score[s] = sum(weights[i,v] for i,v in zip(indexed,s))
            values.append(score[s])
            pairs += 1
        assert all(values[0]>val for val in values[1:])
    top = max(score.values())
    exclusive = {s for s,types in kinds.items() if all(types)}
    suboptimal = {s for s in exclusive if score[s]<top}
    return pairs,len(score),len(exclusive),len(suboptimal)


def main():
    g = refine(bipyramid(4))
    ts = list(oriented_faces(g,22).values())
    cs = cycles(ts,BAD)
    assert len(cs)==1
    failures = [find_cycle(successors(cs,BAD,(bit,))) for bit in (0,1)]
    assert list(map(frozenset,failures))==[frozenset((6,11,8)),frozenset((9,7,17))]
    repaired = cycles(ts,GOOD)
    assert [len(c) for c in repaired]==[3,7,5]
    assert not find_cycle(successors(repaired,GOOD,(0,0,0)))
    controls = test_unions(g,22,[BAD,GOOD])
    print("subdivided octahedron (actual probability, determinant of average, decoded dual routes)",controls)
    assert [r[0] for r in controls]==[0,F(3,4)]
    assert all(r[0]!=r[1] for r in controls)
    for n in (4,6,8,10,12):
        h = bipyramid(n)
        controls = test_unions(h,0,all_thirds(h,0))
        print("bipyramid",n,"flow count and probability comparisons",
              len(controls),dict(Counter((p,d) for p,d,_ in controls)))
    print("rank-one shared switch checks",abstract_control())
    exclusivity = all_partner_control(g,22)
    assert exclusivity==(20,16,2,1)
    print("oriented pairs, second states, exclusively CCW, suboptimal exclusively CCW",exclusivity)


if __name__=="__main__":
    main()
