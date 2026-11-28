"""Check right-angle obstructions and recover conjugated charge-cube signs exactly."""
from itertools import combinations, permutations, product
from random import Random

from large_local_metric_splits import all_locations, cube_graph


def cuboctahedron():
    vertices = [v for v in product((-1, 0, 1), repeat=3) if sum(x*x for x in v) == 2]
    def length(i, j):
        return sum((a-b)**2 for a, b in zip(vertices[i], vertices[j])) // 2
    clauses, types = [], set()
    for i, j in combinations(range(12), 2):
        for k in set(range(12)) - {i, j}:
            lhs, rhs = length(i, k), length(k, j)
            if lhs+rhs == length(i, j):
                clauses.append((i+1, j+1, -k-1))
                types.add((*sorted([lhs, rhs]), lhs+rhs))
    assert {(1, 1, 2), (1, 2, 3), (1, 3, 4)} <= types
    assert list(compatible_words(12, clauses)) == [0, (1 << 12)-1]
    for i, j in combinations(range(12), 2):
        orbit = set()
        for p in permutations(range(3)):
            for signs in product((-1,1), repeat=3):
                transformed = [tuple(v[a]*s for a, s in zip(p, signs)) for v in (vertices[i], vertices[j])]
                orbit.add(tuple(sorted(vertices.index(v) for v in transformed)))
        assert orbit == {(r,s) for r,s in combinations(range(12),2) if length(r,s) == length(i,j)}
    assert all(sum(v[i]*v[j] for v in vertices) == 8*(i == j) for i,j in product(range(3),repeat=2))
    assert all(any(length(i,k) == length(k,l) == length(l,j) == 1 for k,l in product(range(12),repeat=2))
               for i,j in combinations(range(12),2) if length(i,j)==4)
    return len(clauses)


def compatible_words(n, rows):
    all_words = (1 << (1 << n))-1
    planes = [all_words // ((1 << (1 << i))+1) << (1 << i) for i in range(n)]
    allowed = all_words
    for row in rows:
        a,b,c = [planes[abs(x)-1] ^ (all_words if x<0 else 0) for x in row]
        allowed &= (a^b) | (a^c)
    while allowed:
        lowest = allowed & -allowed
        yield lowest.bit_length()-1
        allowed ^= lowest


def basis(rows):
    pivots = {}
    for r in rows:
        while r:
            i = r.bit_length()-1
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    return pivots


def residual(row, pivots):
    for i in sorted(pivots, reverse=True):
        if row >> i & 1:
            row ^= pivots[i]
    return row


def solutions(n, equations):
    # Each row is (mask << 1) | right_hand_side.
    piv = basis(equations)
    assert 0 not in piv
    def solve(free, homogeneous):
        word = free
        for bit, row in sorted(piv.items()):
            rhs = 0 if homogeneous else row & 1
            if ((word & (row >> 1)).bit_count() & 1) != rhs:
                word |= 1 << (bit-1)
        return word
    return solve(0, False), [solve(1 << i, True) for i in range(n) if i+1 not in piv]


def tie(ids):
    return [(a,b,-c) for i in range(len(ids)-2)
            for a,b,c in ((ids[i],ids[i+1],ids[i+2]), (ids[i],ids[i+2],ids[i+1]),
                          (ids[i+1],ids[i+2],ids[i]))]


def charge_graph():
    graph = cube_graph()
    p = len(graph)
    edges = [(v,w) for v, adj in enumerate(graph) for w in adj if v<w]
    stars = [[edges.index(tuple(sorted((v,w)))) for w in adj] for v, adj in enumerate(graph)]
    charges = [int(v==0) for v in range(p)]
    _, _, owners = all_locations(stars,charges,len(edges))
    local = [[None]*16 for _ in range(p)]
    vectors = {}
    for coeff, names in owners.items():
        groups = [[e] for e in names] if names[0][1] in (0,15) else [names]
        for group in groups:
            i = len(vectors)+1
            spin = (2-coeff[0], *(-x for x in coeff[1:])) # twice the unit vector
            assert sum(x*x for x in spin)==4
            vectors[i] = spin
            for v,mask in group:
                local[v][mask]=i
    assert len(vectors)==13*p
    rows = []
    for ids in local:
        for a,c in combinations(range(16),2):
            for b in set(range(16))-{a,c}:
                if (a^c).bit_count() == (a^b).bit_count() + (b^c).bit_count():
                    rows.append((ids[a],ids[c],-ids[b]))
    rows.extend(tie([ids[0] for ids in local]))
    rows.extend(tie([ids[15] for ids in local]))
    def dot(x,y): return sum(a*b for a,b in zip(x,y))
    for row in rows:
        vec = [tuple((1 if i>0 else -1)*x for x in vectors[abs(i)]) for i in row]
        assert sum(dot(a,b) for a,b in combinations(vec,2)) == -4
    units = {vec for vec in vectors.values() if vec[0]==0 and 2 in vec}
    assert len(units)==len(edges)
    assert all(dot(a,b)==0 for a,b in combinations(units,2))
    # All-zero edges satisfy the corrected charge at vertex zero. Evaluate this
    # atom on the good cubes first, keeping the shared-edge events fixed.
    near = {}
    for ids in local[1:]:
        for mask, site in enumerate(ids):
            assert near.setdefault(site, mask & 1) == mask & 1
    for mask, site in enumerate(local[0]):
        near.setdefault(site, int(mask == 15))
    def fails(row):
        return len({near[abs(x)] ^ int(x < 0) for x in row}) == 1
    violations = sum(fails(row) for row in rows)
    distance = min(sum(near.values()), len(near) - sum(near.values()))
    assert 0 < violations <= 400 and distance >= p
    print(f'Corrected charges give {violations} violations at distance {distance} from the optimum pair')
    return len(vectors),rows


def decode(n, rows):
    graph = [{i} for i in range(n)]
    scopes = []
    for row in rows:
        sites = tuple(sorted(abs(x)-1 for x in row))
        scopes.append(sites)
        for v in sites: graph[v].update(sites)
    menu = set(scopes) | {tuple(sorted(s)) for s in graph if len(s)==16}
    local = []
    for s in menu:
        names = {v:i+1 for i,v in enumerate(s)}
        small = [tuple(names[abs(x)-1]*(1 if x>0 else -1) for x in row)
                 for row,scope in zip(rows,scopes) if all(v in names for v in scope)]
        words = list(compatible_words(len(s),small))
        local.append((s, words))
    def project(w,s):
        return sum(((w>>i)&1)<<j for j,i in enumerate(s))
    eq = []
    ranks = []
    for _ in range(2):
        root, free = solutions(n,eq)
        for s,words in local:
            subroot = project(root,s)
            freeproj = basis(project(w,s) for w in free)
            good = [w for w in words if not residual(w^subroot,freeproj)]
            assert good
            span = basis(w^good[0] for w in good)
            _, normals = solutions(len(s), [v<<1 for v in span.values()])
            for h in normals:
                lifted = sum(1<<(v+1) for j,v in enumerate(s) if h>>j&1)
                eq.append(lifted | ((good[0]&h).bit_count() % 2))
        eq = list(basis(eq).values())
        ranks.append(len(eq))
    root,free = solutions(n,eq)
    assert free==[(1<<n)-1]
    return root,ranks


if __name__ == '__main__':
    print(f'{cuboctahedron()} cuboctahedral right-angle rows, 4096 words, 66 pair-orbit membership tests')
    n, rows = charge_graph()
    rng = Random(713)
    indices = list(range(n))
    rng.shuffle(indices)
    secret = rng.randrange(1<<n)
    def disguise(x):
        j = indices[abs(x)-1]
        return (j+1)*(1 if x>0 else -1)*(-1 if secret>>j&1 else 1)
    hidden = [tuple(disguise(x) for x in row) for row in rows]
    rng.shuffle(hidden)
    decoded,ranks = decode(n,hidden)
    assert decoded in (secret, ((1<<n)-1)^secret)
    print(f'{n} hidden sites, {len(rows)} verified Gram equations, 12 orthogonal sign events; binary ranks {ranks}')
