"""Native NAE equal-energy moves, cubic Boolean gate, and signed torus quotient."""

from collections import Counter
from itertools import combinations, product
from random import Random


def loss(rows, bits):
    return sum(len({bits[abs(x)-1]*(1 if x>0 else -1) for x in row}) == 1 for row in rows)


def features(rows):
    result = Counter()
    for row in rows:
        for u,v in combinations(row,2):
            edge = tuple(sorted((abs(u)-1,abs(v)-1)))
            result[edge] += 1 if u*v > 0 else -1
    return {e:j for e,j in result.items() if j}


def local_control():
    rows = [(1,2,t) for t in (3,4,5,6)]+[(1,3,-4)]
    pairs = features(rows)
    acted = []
    for word in product((-1,1),repeat=6):
        u,v,a,b,c,d = word
        field = 4*v+2*a+c+d
        switched = (u if field else -u,)+word[1:]
        assert (field == 0) == (a == c == d == -v)
        assert loss(rows,word) == loss(rows,switched)
        assert 4*loss(rows,word)-len(rows) == sum(w*word[i]*word[j] for (i,j),w in pairs.items())
        preferred = (-v,)+word[1:]
        assert loss(rows,preferred) <= loss(rows,word)
        assert loss(rows,preferred) == int(-v == a == -b)
        if u == v and not loss(rows,word):
            assert switched == preferred
        if v == u == b == 1:
            acted.append(int(field == 0))
    # Third finite difference (the truth-table parity) witnesses degree 3.
    assert len(acted) == 8 and sum(acted)%2 == 1
    return 64


def torus_control(length,seed):
    m = length**2
    rows = []
    def site(r,c):
        return 1+(r%length)*length+(c%length)
    for r,c in product(range(length),repeat=2):
        v = site(r,c)
        u = m+v
        a,b,w,z = site(r-1,c),site(r+1,c),site(r,c-1),site(r,c+1)
        rows.extend((u,v,t) for t in (a,b,w,z))
        rows.append((u,a,-b))
    rng = Random(seed)
    perm = list(range(2*m))
    rng.shuffle(perm)
    gauges = [rng.choice((-1,1)) for _ in perm]
    def rename(lit):
        return (perm[abs(lit)-1]+1)*gauges[abs(lit)-1]*(1 if lit>0 else -1)
    printed = [tuple(flip*rename(lit) for lit in row)
               for row in rows for flip in [rng.choice((-1,1))]]
    rng.shuffle(printed)
    coeff = features(printed)
    degree = Counter(abs(x)-1 for row in printed for x in row)
    merges = {}
    for u in (i for i in degree if degree[i]==5):
        incident = [(i if j==u else j,w) for (i,j),w in coeff.items() if u in (i,j)]
        v,w = max(incident,key=lambda t:abs(t[1]))
        assert abs(w) == 4 and 2*abs(w)==sum(abs(a) for _,a in incident)
        merges[u] = (v,-1 if w>0 else 1)
    assert len(merges) == m and set(merges).isdisjoint(v for v,_ in merges.values())
    assert sum(abs(w)==4 for w in coeff.values()) == m
    residual = []
    arcs = {v:[] for v,_ in merges.values()}
    for row in printed:
        new = []
        for lit in row:
            i = abs(lit)-1
            v,sgn = merges.get(i,(i,1))
            new.append((v+1)*sgn*(1 if lit>0 else -1))
        if not any(-x in new for x in new):
            residual.append(tuple(new))
            owner = next(abs(lit)-1 for lit in row if abs(lit)-1 in merges)
            head = merges[owner][0]
            a = next(abs(lit)-1 for lit in row if abs(lit)-1!=owner and
                     abs(coeff.get(tuple(sorted((owner,abs(lit)-1))),0))==2)
            signs = {abs(lit)-1: 1 if lit>0 else -1 for lit in new}
            relation = -signs[head]*signs[a]
            arcs[head].append((a,relation))
            arcs[a].append((head,relation))
    # Choose opposite literals at the head and the magnitude-two neighbor.
    # On this family the resulting parity graph is consistent after every
    # hidden gauge, and a traversal produces a word using only printed data.
    decoded = [0]*(2*m)
    for root in arcs:
        if decoded[root]:
            continue
        decoded[root] = 1
        stack = [root]
        while stack:
            v = stack.pop()
            for a,relation in arcs[v]:
                target = decoded[v]*relation
                if not decoded[a]:
                    decoded[a] = target
                    stack.append(a)
                assert decoded[a] == target
    for u,(v,sgn) in merges.items():
        decoded[u] = sgn*decoded[v]
    assert loss(printed,decoded) == 0
    assert len(residual) == m and all(len(set(map(abs,row)))==3 for row in residual)
    checkerboard = [(-1)**(r+c) for r,c in product(range(length),repeat=2)]
    def encoded(native):
        signs = [0]*len(perm)
        for i,b in enumerate(native):
            signs[perm[i]] = gauges[i]*b
        return signs
    for _ in range(31):
        native = checkerboard + [rng.choice((-1,1)) for _ in range(m)]
        assert loss(printed,encoded(native)) == 0
        raw = encoded([rng.choice((-1,1)) for _ in range(2*m)])
        rep = raw.copy()
        for u,(v,sgn) in merges.items():
            rep[u] = sgn*raw[v]
        assert loss(residual,rep) == loss(printed,rep) <= loss(printed,raw)
    worst = encoded(checkerboard+checkerboard)
    best = encoded(checkerboard+[-v for v in checkerboard])
    def stratum(bits):
        return sum(w*bits[i]*bits[j] for (i,j),w in coeff.items() if abs(w)==4)
    assert loss(printed,worst) == loss(printed,best) == 0
    assert (stratum(worst),stratum(best)) == (4*m,-4*m)
    return m,len(printed)


if __name__ == "__main__":
    print(f"{local_control()} exact local sign words and the nonzero third difference")
    for length in (6,8,10):
        sites,rows = torus_control(length,901+length)
        print(f"{rows} hidden signed rows: {sites} unforced merges, {sites} residual rows")
