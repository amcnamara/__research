"""Connected port-rank compression and the sharp Schur profile bounds."""

from itertools import combinations, permutations, product
from random import Random

from affine_readouts import components, feasible, predicted
from framed_schur_targets import inverse_rhs


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


def linear(cols, mask):
    value = 0
    for i in bits(mask):
        value ^= cols[i]
    return value


def rank(cols):
    pivots = {}
    for x in cols:
        while x:
            lead = x.bit_length()
            if lead not in pivots:
                pivots[lead] = x
                break
            x ^= pivots[lead]
    return len(pivots)


def make_graph(n, edges):
    graph = [0]*n
    for u,v in edges:
        graph[u] |= 1 << v
        graph[v] |= 1 << u
    return graph


def lc(graph, v):
    return [r ^ (graph[v] ^ (1 << i)) if graph[v] >> i & 1 else r
            for i,r in enumerate(graph)]


def connected(graph):
    seen, todo = 1,1
    while todo:
        nxt = 0
        for u in bits(todo):
            nxt |= graph[u]
        todo = nxt & ~seen
        seen |= todo
    return seen == (1 << len(graph))-1


def responses(graph, tags, r):
    result = set()
    for choice in product(range(3), repeat=len(graph)):
        sel = [i for i,t in enumerate(choice) if t]
        a = [sum(((graph[i] >> j) & 1) << h for h,j in enumerate(sel)) ^
             ((choice[i]-1) << v) for v,i in enumerate(sel)]
        inv = inverse_rhs(a,[tags[i] for i in sel])
        if inv is None:
            continue
        rows = [linear(inv,sum(((tags[i] >> j)&1) << h for h,i in enumerate(sel)))
                for j in range(r)]
        result.add(tuple(rows))
    return result


def compressed(graph,tags,r):
    # Work on the full port graph. Record the individual terminal shears.
    while len(graph)>r:
        n = len(graph)
        v = next(i for i in range(n) if rank(tags[:i]+tags[i+1:])==r)
        u = next(bits(graph[v]))
        proc = [row | (tag << n) for row,tag in zip(graph,tags)]
        proc += [sum(((x >> j)&1) << i for i,x in enumerate(tags)) for j in range(r)]
        for ops in [[],[v],[u,v,u]]:
            candidate = proc
            shear = 0
            for j in ops:
                shear ^= candidate[j] >> n
                candidate = lc(candidate,j)
            surv = [i for i in range(n) if i!=v]
            g = [sum(((candidate[i] >> j)&1) << a for a,j in enumerate(surv)) for i in surv]
            t = [candidate[i] >> n for i in surv]
            if not connected(g) or rank(t)!=r:
                continue
            shift = tuple((candidate[n+i] >> n) ^ (((shear >> i)&1) << i) for i in range(r))
            yield g,t,shift
            graph,tags = g,t
            break
        else:
            raise AssertionError('no connected rank-preserving child')


def pack(rows):
    return sum(((rows[i] >> j)&1) << (i*(i+1)//2+j) for i in range(len(rows)) for j in range(i+1))


def congruence(rows, cols):
    return tuple(linear(cols,linear(rows,sum(((c >> j)&1) << i for i,c in enumerate(cols))))
                 for j in range(len(rows)))


def translated(rows,shift):
    return tuple(x^y for x,y in zip(rows,shift))


def census():
    basis = (1,2,4)
    shapes = [make_graph(3,[(0,1),(1,2)]), make_graph(3,combinations(range(3),2)),
              make_graph(4,[(0,1),(1,2),(2,3)])]
    tables = []
    orbits = []
    for i,g in enumerate(shapes):
        t = basis if i!=2 else (1,2,2,4)
        table = responses(g,t,3)
        tables.append({pack(z) for z in table})
        orbits.append({frozenset(pack(congruence(z,f)) for z in table)
                       for f in permutations(range(1,8),3) if rank(f)==3})
    minima = [[min(len({a^b for a in t for b in u}) for u in oo) for oo in orbits]
              for t in tables]
    assert [len(t) for t in tables] == [16,16,31]
    assert minima == [[59,59,64],[59,59,64],[64,64,64]]
    return [len(o) for o in orbits],minima


def small_graphs():
    total = 0
    tight = 0
    for n in range(1,6):
        edges = list(combinations(range(n),2))
        # All connected graphs on at most four vertices, and regular seeded samples on five.
        masks = range(1 << len(edges)) if n<=4 else list(range(0,1<<len(edges),17))+[(1<<len(edges))-1]
        for x in masks:
            g = make_graph(n,[e for j,e in enumerate(edges) if x >> j & 1])
            if not connected(g):
                continue
            tab = responses(g,[1<<i for i in range(n)],n)
            bound = (n+1) << (n-1)
            assert len(tab)>=bound
            if x == (1 << len(edges))-1:
                assert len(tab)==bound
            tight += len(tab)==bound
            total += 1
    return total,tight


def compressions():
    rng = Random(648332)
    instances = steps = 0
    for r in (1,2,3,4):
        for n in range(r+1,min(r+4,7)+1):
            for _ in range(5):
                edges = {(rng.randrange(i),i) for i in range(1,n)}
                edges.update(e for e in combinations(range(n),2) if rng.randrange(3)==0)
                g = make_graph(n,edges)
                t = [1<<i for i in range(r)] + [rng.randrange(1<<r) for _ in range(n-r)]
                rng.shuffle(t)
                tab = responses(g,t,r)
                assert rank([pack(v) for v in tab])==r*(r+1)//2
                for gg,tt,sh in compressed(g,t,r):
                    child = responses(gg,tt,r)
                    assert all(translated(v,sh) in tab for v in child)
                    tab = child
                    steps += 1
                instances += 1
    return instances,steps


def bridge_degrees(graph,tags,u,v):
    rest = ((1 << len(graph))-1) ^ (1 << u) ^ (1 << v)
    pieces = list(components(graph,rest))
    # The caller has checked that both sides of the bridge have port rank three.
    if any(rank([tags[i] for i in bits(c)])>=2 for c in pieces):
        return {0,3,5,6}
    degrees = set()
    for a,b in product(range(2),repeat=2):
        fixed = ((a << u) | (b << v))
        states = {(linear(tags,fixed),b,a)}
        for c in pieces:
            side = u if graph[u]&c else v
            assert not graph[v if side==u else u]&c
            choice = a if side==u else b
            ids = list(bits(c))
            w = next((tags[i] for i in ids if tags[i]),0)
            labels = [int(bool(tags[i])) | (((graph[side] >> i)&1) << 1) for i in ids]
            coeff = (w.bit_count()%2) | (choice << 1)
            marks = sum((((l&coeff).bit_count()%2) << j) for j,l in enumerate(labels))
            rows = [sum(((graph[i] >> j)&1) << z for z,j in enumerate(ids)) for i in ids]
            switched = [row ^ (marks ^ (1<<j)) if marks >> j & 1 else row
                        for j,row in enumerate(rows)]
            contrib = [(w if t&1 else 0,(t >> 1) if side==u else 0,(t >> 1) if side==v else 0)
                       for t in range(4) if not ((t&coeff).bit_count()%2) and predicted(switched,labels,t)]
            states = {(d^e,x^z,y^h) for d,x,y in states for e,z,h in contrib}
        degrees.update(d for d,x,y in states if (not a or x==tags[u].bit_count()%2)
                       and (not b or y==tags[v].bit_count()%2))
    return degrees


def bridges():
    rng = Random(49832)
    g = make_graph(6,[(0,1),(0,2),(0,3),(3,4),(3,5)])
    named = [3,1,4,3,2,7]
    marks = sum((w.bit_count()%2) << i for i,w in enumerate(named))
    assert bridge_degrees(g,named,0,3)=={linear(named,s) for s in range(64) if feasible(g,marks,s)}=={0,3,6}
    cases = size_three = 0
    for n in (6,8,10,12):
        m = n//2
        for mode in (0,1):
            for _ in range(20):
                ed = [(0,m)]
                tags = []
                for start in (0,m):
                    edges = {(0,j) for j in range(1,m)} if mode==0 else {(rng.randrange(j),j) for j in range(1,m)}
                    if mode:
                        edges.update(e for e in combinations(range(m),2) if rng.randrange(3)==0)
                    ed.extend((i+start,j+start) for i,j in edges)
                    while True:
                        t = [rng.randrange(8) for _ in range(m)]
                        if rank(t)==3:
                            tags.extend(t)
                            break
                graph = make_graph(n,ed)
                marks = sum((x.bit_count()%2) << j for j,x in enumerate(tags))
                actual = {linear(tags,s) for s in range(1<<n) if feasible(graph,marks,s)}
                assert bridge_degrees(graph,tags,0,m)==actual
                cases += 1
                size_three += len(actual)==3
    return cases,size_three


if __name__ == '__main__':
    print('basis-change orbits and pair minima',census())
    print('independent-tag connected graphs and tight cases',small_graphs())
    print('rank-compression systems and verified shifted steps',compressions())
    print('rank-three bridge degree lists and deficient cases',bridges())
