"""Check the fixed-point cut compiler, rooted contractions and cographic identity."""
from collections import defaultdict
from itertools import combinations, product
from random import Random
from math import comb

from marked_rank_one_pins import field


class Model:
    def __init__(self, alpha, degree):
        self.alpha = alpha
        self.mul = field(degree)
        self.size = len(self.mul)

    def edge(self, weight, x, y):
        return weight ^ int(x == y)

    def product(self, values):
        result = 1
        for value in values:
            result = self.mul[result][value]
        return result


class Network:
    def __init__(self):
        self.n = 1
        self.edges = []

    def vertex(self):
        v = self.n
        self.n += 1
        return v

    def link(self,u,v,tag=None):
        self.edges.append((u,v,tag))


def build(model,n,clauses,visible,bipartite):
    g = Network()
    pos = [g.vertex() for _ in range(n)]
    neg = [g.vertex() for _ in range(n)]
    def forbid(u,v):
        for _ in range(model.size-1):
            z = g.vertex()
            for a in (0,0,u,v):
                g.link(z,a)
    def disjoin(literals):
        z = g.vertex()
        for v in literals:
            forbid(z,v)
    for u,v in zip(pos,neg):
        forbid(u,v)
        disjoin([u,v])
    for clause in clauses:
        disjoin([pos[i-1] if i>0 else neg[-i-1] for i in clause])
    for i in visible:
        if bipartite:
            middle = g.vertex()
            g.link(0,middle,i)
            g.link(middle,pos[i])
        else:
            g.link(0,pos[i],i)
    return g


def split(g):
    small = Network()
    copies = [[] for _ in range(g.n)]
    for u,v,_ in g.edges:
        for w in (u,v):
            copies[w].append(0 if w==0 and not copies[w] else small.vertex())
    for path in copies:
        for u,v in zip(path,path[1:]):
            z = small.vertex()
            small.link(u,z)
            small.link(z,v)
    used = [0]*g.n
    for u,v,tag in g.edges:
        a,b = copies[u][used[u]],copies[v][used[v]]
        used[u] += 1
        used[v] += 1
        small.link(a,b,tag)
    return small


def graph_checks(g,want_bipartite):
    adj = [set() for _ in range(g.n)]
    for u,v,_ in g.edges:
        assert u!=v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    assert max(map(len,adj))<=3
    seen = {0:0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen[v] = 1-seen[u]
                stack.append(v)
            elif want_bipartite:
                assert seen[v]!=seen[u]
    assert len(seen)==g.n


def contract(g,model,values):
    """Exact binary variable elimination on the graph as emitted."""
    currents = []
    for u,v,t in g.edges:
        scope = tuple(sorted({u,v}-{0}))
        weight = model.alpha if t is None else values[t]
        table = []
        for x in range(1<<len(scope)):
            state = {w:(x>>j)&1 for j,w in enumerate(scope)}
            table.append(model.edge(weight,state.get(u,0),state.get(v,0)))
        currents.append((scope,table))
    active = set(range(1,g.n))
    while active:
        scopes = defaultdict(set)
        for scope,_ in currents:
            for v in scope:
                scopes[v].update(scope)
        v = min(active,key=lambda v:(len(scopes[v]),v))
        active.remove(v)
        bundle = [(s,a) for s,a in currents if v in s]
        currents = [(s,a) for s,a in currents if v not in s]
        rest = tuple(sorted(scopes[v]-{v}))
        assert len(rest)<15
        positions = [(tuple((rest+(v,)).index(w) for w in s),a) for s,a in bundle]
        table = []
        for x in range(1<<len(rest)):
            value = 0
            for z in range(2):
                word = x | (z<<len(rest))
                value ^= model.product(a[sum(((word>>j)&1)<<i for i,j in enumerate(pos))]
                                       for pos,a in positions)
            table.append(value)
        currents.append((rest,table))
    return model.product(a[0] for _,a in currents)


def truth(model,n,clauses,visible,values):
    answer = 0
    for word in range(1<<n):
        if all(any(bool(word & (1<<(abs(t)-1))) == (t>0) for t in c) for c in clauses):
            answer ^= model.product(model.edge(values[i],0,(word>>i)&1) for i in visible)
    return answer


def local_checks():
    checked = 0
    for degree in (2,3,4,5):
        for alpha in range(2,1<<degree):
            m = Model(alpha,degree)
            for a,b in product((0,1),repeat=2):
                value = 0
                for z in (0,1):
                    value ^= m.product(m.edge(alpha,z,w) for w in (0,0,a,b))
                assert m.product([value]*(m.size-1)) == 1-(a&b)
                path = m.mul[m.edge(alpha,a,0)][m.edge(alpha,0,b)] ^ m.mul[m.edge(alpha,a,1)][m.edge(alpha,1,b)]
                assert path == int(a==b)
                checked += 1
    return checked


def cographic():
    rng = Random(910)
    m = Model(2,2)
    counts = 0
    for n in range(2,7):
        for _ in range(8):
            edges = [(i,i+1) for i in range(n-1)]
            edges += [e for e in combinations(range(n),2) if e not in edges and rng.randrange(3)==0]
            weights = [rng.randrange(4) for e in edges]
            cut_sum = 0
            for y in range(1<<(n-1)):
                x = y << 1
                cut_sum ^= m.product(m.edge(t,(x>>u)&1,(x>>v)&1) for (u,v),t in zip(edges,weights))
            deletion_sum = 0
            for removed in range(1<<len(edges)):
                seen = {0}
                for _ in range(n):
                    for i,(u,v) in enumerate(edges):
                        if not (removed>>i)&1 and (u in seen or v in seen):
                            seen.update((u,v))
                if len(seen)==n:
                    deletion_sum ^= m.product(w for i,w in enumerate(weights) if (removed>>i)&1)
            assert cut_sum == deletion_sum
            counts += 1
    return counts


def gauge_checks():
    rng = Random(2208)
    m = Model(2,2)
    checked = 0
    for n in range(2,8):
        for _ in range(8):
            g = Network()
            g.n = n
            pairs = [(a,b) for a in range(0,n,2) for b in range(1,n,2)]
            for a,b in pairs:
                if abs(a-b)==1 or rng.randrange(3)==0:
                    g.link(a,b,len(g.edges) if rng.randrange(2) else None)
            tags = [t for _,_,t in g.edges if t is not None]
            values = {t:rng.randrange(4) for t in tags}
            square = lambda z:m.mul[z][z]
            conj = square(contract(g,m,{t:square(x) for t,x in values.items()}))
            assert conj == contract(g,m,{t:1^x for t,x in values.items()})
            binary = {t:m.alpha^rng.randrange(2) for t in tags}
            assert contract(g,m,binary) in [0,1]
            checked += 1
    return checked


def add(first,second,scale=1):
    result = first.copy()
    for k,v in second.items():
        result[k] = (result.get(k,0)+scale*v)%3
        if not result[k]:
            del result[k]
    return result


def multiply(first,second):
    result = {}
    for a,x in first.items():
        for b,y in second.items():
            key = a^b
            result[key] = (result.get(key,0)+x*y)%3
            if not result[key]:
                del result[key]
    return result


def signed_value(poly,x):
    return sum(v * (-1 if (k&x).bit_count()%2 else 1) for k,v in poly.items())%3


def spectrum_checks():
    rng = Random(3102)
    m = Model(2,2)
    rho = m.mul[m.alpha][m.mul[1^m.alpha].index(1)]
    phases = [1,rho,m.mul[rho][rho]]
    tests = 0
    for nu in range(3):
        for _ in range(12):
            d,t = 5,10
            rows = [rng.randrange(1<<d) for _ in range(t)]
            offset = rng.randrange(1<<t)
            words = [1<<i for i in range(nu)]
            for i in range(nu):
                words[i] |= rng.randrange(1<<(t-nu))<<nu
            kernel = [0]
            for k in words:
                kernel += [u^k for u in kernel]
            delta = []
            for k in kernel[1:]:
                row = {}
                for i,l in enumerate(rows):
                    if k>>i&1:
                        row = add(row,{l:1},-1 if offset>>i&1 else 1)
                delta.append(row)
            poly = {}
            for vals in product(range(3),repeat=len(delta)):
                value = 1
                for val in vals:
                    value ^= phases[val]
                if not value:
                    continue
                term = {0:1}
                for row,v in zip(delta,vals):
                    linear = add(row,{0:v},-1)
                    term = multiply(term,add({0:1},multiply(linear,linear),-1))
                poly = add(poly,term)
            actual = []
            for a in range(1<<d):
                word = offset ^ sum(((l&a).bit_count()%2)<<i for i,l in enumerate(rows))
                v = 0
                for k in kernel:
                    v ^= phases[(word^k).bit_count()%3]
                actual.append(int(v!=0))
                assert signed_value(poly,a)==actual[-1]
            assert bool(poly)==bool(any(actual))
            bound = sum(comb(t,j) for j in range(min(t,2*len(delta))+1))
            assert len(poly)<=bound
            tests += 1
    for d in range(2,6):
        support = 0
        mask = (1<<d)-1
        for u in range(1<<(2*d)):
            coeff = sum((-1 if (u&x).bit_count()%2 else 1)
                        for x in range(1<<(2*d)) if ((x&mask)&(x>>d)).bit_count()%2)
            support += int(coeff%3!=0)
        assert support>=4**d-1
    return tests


def compiler_checks():
    m = Model(2,2)
    count = transformed = size = 0
    examples = [(1,[(1,)]),(1,[(1,),(-1,)]),(2,[(1,2),(-1,2)]),
                (3,[(-1,-2,3),(1,-3),(2,-3)])]
    rng = Random(540)
    for n,cs in examples:
        for formal in (False,True):
            visible = list(range(n)) if formal else []
            for bip in (False,True):
                g = build(m,n,cs,visible,bip)
                h = split(g)
                graph_checks(h,bip)
                size = max(size,h.n)
                for _ in range(2 if visible else 1):
                    values = {i:rng.randrange(4) for i in visible}
                    expected = truth(m,n,cs,visible,{i:v^(m.alpha if bip else 0) for i,v in values.items()})
                    assert contract(g,m,values)==expected
                    count += 1
                    if n==1:
                        assert contract(h,m,values)==expected
                        transformed += 1
    return count,transformed,size


if __name__ == '__main__':
    print('field-point gate and equality tests',local_checks())
    print('rooted graph / deletion-polynomial comparisons',cographic())
    print('compiled contractions, independent subcubic contractions, max expanded vertices',compiler_checks())
    print('bipartite F4 conjugation and translated-bit tests',gauge_checks())
    print('small-nullity Walsh algorithms and four inner-product spectra',spectrum_checks())
