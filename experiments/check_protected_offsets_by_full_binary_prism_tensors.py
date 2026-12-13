"""Work on the actual binary spaces of symmetric tables, including all repeated indices."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product


def locations(row):
    while row:
        low = row & -row
        yield low.bit_length()-1
        row ^= low


def solve(rows,n):
    """Null basis of homogeneous constraints, pivot on the last coordinate."""
    high = {}
    for r in rows:
        while r:
            j = r.bit_length()-1
            if j not in high:
                high[j] = r
                break
            r ^= high[j]
    for free in sorted(set(range(n))-high.keys()):
        x = 1<<free
        for i,r in sorted(high.items()):
            if (x&r).bit_count()&1:
                x |= 1<<i
        yield x


def gate_space(clauses):
    """Two input values at each wire and the satisfied local records at each clause."""
    variables = sorted({abs(lit) for row in clauses for lit in row})
    scopes = [[{v:0},{v:1}] for v in variables]
    for row in clauses:
        scope = sorted({abs(lit) for lit in row})
        records = (dict(zip(scope,w,strict=True)) for w in product(range(2),repeat=len(scope)))
        scopes.append([z for z in records if any(z[abs(x)]==(x>0) for x in row)])
    groups,records = [],[]
    for group in scopes:
        groups.append(tuple(range(len(records),len(records)+len(group))))
        records.extend(group)
    def conflict(i,j):
        return any(records[i][v]!=records[j][v] for v in records[i].keys() & records[j].keys())
    return groups,conflict


class Space:
    def __init__(self,groups,conflict,d):
        self.groups,self.d = groups,d
        self.n = sum(map(len,groups))
        same = set(pair for group in groups for pair in combinations(group,2))
        deny = {(i,j) for i,j in combinations(range(self.n),2) if (i,j) in same or conflict(i,j)}
        self.compatible = lambda t: deny.isdisjoint(combinations(sorted(t),2))
        keep = (t for t in multisets(range(self.n),d) if self.compatible(t))
        self.units = {t:1<<i for i,t in enumerate(keep)}
        self.fibers = []
        rows = []
        for prefix in multisets(range(self.n),d-1):
            checks = [sum(self(*prefix,i) for i in group) for group in groups]
            rows.extend(x^checks[0] for x in checks[1:])
            self.fibers.append(checks)
        self.basis = tuple(solve(rows,len(self.units)))
        self.mu = sum(self(*([i]*d)) for i in groups[0])
        for x in self.basis:
            level = (x & self.mu).bit_count()%2
            for group in groups:
                assert sum(bool(x&self(*([i]*d))) for i in group)%2==level
            assert all(len({(x&r).bit_count()%2 for r in row})==1 for row in self.fibers)

    def __call__(self,*indices):
        return self.units.get(tuple(sorted(indices)),0)


def residue(f,p):
    while f.bit_length()>=p.bit_length():
        f ^= p<<(f.bit_length()-p.bit_length())
    return f


@cache
def encoding(n):
    """Enumerate all Q² coordinate forms, aggregate equal ones and price every word."""
    Q = 1<<(64*n-1).bit_length()
    distribution = count_image([1<<i for i in range(n)],Q,n)
    a = [distribution[j] for j in range(1<<n)]
    for i in range(n):
        for j in range(1<<n):
            if not j>>i&1:
                u,v = a[j],a[j^(1<<i)]
                a[j],a[j^(1<<i)] = u+v,u-v
    weights = [(Q*Q-s)//2 for s in a]
    U = Q*Q//2
    assert weights[0]==0 and min(weights[1:])*64>=63*U and max(weights)==U
    return Q,distribution,weights


def hostile():
    # An actual forced-zero input. The second and third variables can each vary.
    blocks,conflict = gate_space(((-1,2),(-2,3),(-3,-1)))
    solutions = [t for t in product(*blocks) if all(not conflict(i,j) for i,j in combinations(t,2))]
    assert len(solutions)==3 and all(t[0]==0 for t in solutions)
    s = Space(blocks,conflict,2)
    # Prescribe the diagonal. Compute each allowed two-block transport by itself.
    selected = {0,1,blocks[3][1],blocks[3][2],blocks[5][0],blocks[5][2]}
    M = sum(s(i,i) for i in selected)
    for A,B in combinations(blocks,2):
        edges = [(i,j) for i in A for j in B if s(i,j)]
        demand = sum(1<<i for i in A+B if i in selected)
        def fills(mask):
            value = 0
            for k in locations(mask):
                i,j = edges[k]
                value ^= (1<<i)|(1<<j)
            return value==demand
        match = next(mask for mask in range(1<<len(edges)) if fills(mask))
        M |= sum(s(*edges[k]) for k in locations(match))
    assert M&s(1,1) and (M&s.mu).bit_count()%2==0
    assert all(len({(M&v).bit_count()%2 for v in row})==1 for row in s.fibers)
    Q,F,W = encoding(s.n)
    assert s.n==15 and Q==1024
    rows = [sum(1<<j for j in range(s.n) if M&s(i,j)) for i in range(s.n)]
    images = [0]
    for line in rows:
        images += [line^y for y in images]
    measured = sum(m*W[images[x]] for x,m in F.items())
    t = (Q*Q//2)**2
    assert 0<measured<=2*t
    print("forced binary diagonal",blocks,sorted(selected),rows,len(s.basis),measured,2*t)
    for d in (3,4):
        space = Space(blocks,conflict,d)
        print("same clauses",d,len(space.units),len(space.basis),
              sum(bool(v&space(*([1]*d))) for v in space.basis))
        assert all(not v&space(*([1]*d)) for v in space.basis)
        actual = [sum(1<<i for i in sol) for sol in solutions]
        # A different, flexible label switches in this same satisfiable circuit.
        a,b = actual[0],actual[-1]
        common = (W[a]+W[b]-W[a^b])//2
        distance = W[a]**d+W[b]**d-2*common**d
        assert 0<distance<=2*(Q*Q//2)**d
        print("close kernel difference",distance,2*(Q*Q//2)**d,flush=True)


def tabulate(generators):
    out = [0]
    for value in generators:
        out.extend([w^value for w in out])
    return out


def flattening(rows):
    """A = C B for a basis B of input rows at original positions chosen greedily."""
    pivots,indices,coordinates = {},[],[]
    for i,v in enumerate(rows):
        rep = 0
        while v:
            k = v.bit_length()-1
            if k not in pivots:
                nxt = 1<<len(indices)
                pivots[k] = v,rep^nxt
                indices.append(i)
                rep = nxt
                break
            d,r = pivots[k]
            rep ^= r
            v ^= d
        coordinates.append(rep)
    return indices,coordinates


def count_image(rows,Q,n):
    """Distribution of all Q² forms after restricting to the column space of C."""
    k = Q.bit_length()-1
    f = next(g for g in range(Q+1,2*Q,2)
             if all(residue(g,h) for h in range(2,1<<(k//2+1))))
    result = Counter()
    for z in range(Q):
        forms = [0]*k
        power = 1
        for mask in rows:
            for j in locations(power):
                forms[j] ^= mask
            u = 0
            for j in locations(z):
                u ^= power<<j
            power = residue(u,f)
        result.update(tabulate(forms))
    assert result.total()==Q**2 and max(result)<1<<n
    return result


def count_cube(rows,m):
    """Compute all entries of E^3 T by multiplicity, never store the long encoded word."""
    import numpy as np
    basis,C = flattening(rows)
    n,r = len(rows),len(basis)
    Q = 1<<(64*n-1).bit_length()
    F = count_image(C,Q,r)
    f = np.array([F[i] for i in range(1<<r)],dtype=np.int64)
    weight = f.copy()
    for i in range(r):
        panel = weight.reshape((-1,2,1<<i))
        left,right = panel[:,0].copy(),panel[:,1].copy()
        panel[:,0],panel[:,1] = left+right,left-right
    weight = (Q*Q-weight)//2
    assert min(weight[1:])*128>=63*Q*Q and max(weight)*2<=Q*Q
    # C is the identity on the basis. Symmetry permits the same compression in all coordinates.
    def bit(i,j,k):
        return (rows[i]>>(n*j+k))&1
    directions = [np.array(tabulate([sum(bit(i,j,k)<<l for l,k in enumerate(basis))
                                     for j in basis]),dtype=np.int32) for i in basis]
    for i,j,k in product(range(n),repeat=3):
        y = 0
        for high in locations(C[i]):
            y ^= int(directions[high][C[j]])
        assert (y&C[k]).bit_count()%2 == bit(i,j,k)
    assert r<=15 and m<n
    # Walk the first linear form in Gray order. The last two coordinates are one
    # integer dot product bounded by Q^4, promoted to Python before multiplying again.
    image = np.zeros(1<<r,dtype=np.int32)
    full = active = 0
    U = Q**2//2
    assert Q**4<2**63
    for h in range(1<<r):
        if h:
            image ^= directions[(h&-h).bit_length()-1]
        a = h^(h>>1)
        copies = int(f[a])
        occupied = int(weight[image]@f)
        if image[C[m]]:
            assert 2*64**2*occupied>=3*(63*U)**2
            active += copies
        full += copies*occupied
    assert 2*64*active>=3*63*U and 4*64**3*full>=9*(63*U)**3
    assert full>2*U**3
    print("degree-three protected",n,r,Q,active,full,2*U**3)


def invisible():
    """Abstract compatibility control. Five places cannot all take distinct colors in four."""
    groups = [list(range(4*i,4*i+4)) for i in range(5)]
    s = Space(groups,lambda i,j:i%4==j%4,3)
    # A fixed elimination order supplies this short witness. We separately verify
    # every constraint after embedding it in the satisfiable system.
    T = s.basis[0]^s.basis[45]
    assert T&s(0,0,0) and not (T&s.mu).bit_count()%2
    # A common spare option makes the instance satisfiable. The binary flag reports
    # whether place zero chose color zero, and therefore must be zero.
    extended = [row+[20+i] for i,row in enumerate(groups)]+[[25,26]]
    def clash(i,j):
        if j>=25:
            return i in extended[0] and ((j==26)!=(i==0))
        return ((i>=20)!=(j>=20)) or (j<20 and i%4==j%4)
    def ok(t):
        return all(i==j or (not clash(i,j) and
                   not any(i in g and j in g for g in extended))
                   for i,j in combinations(sorted(t),2))
    assert [t for t in product(*extended) if ok(t)]==[(20,21,22,23,24,25)]
    n = 27
    substitutes = [[i] if i<20 else [] for i in range(25)]+[[1,2,3],[0]]
    @cache
    def entry(i,j,k):
        return sum(bool(T&s(*v)) for v in product(substitutes[i],substitutes[j],substitutes[k]))%2
    assert entry(26,26,26)==1 and entry(25,25,25)==1
    out = []
    for i in range(n):
        row = 0
        for j in range(n):
            assert len({sum(entry(i,j,k) for k in g)%2 for g in extended})==1
            for k in range(n):
                b = entry(i,j,k)
                assert b==entry(k,i,j)==entry(i,k,j)
                if b:
                    assert ok((i,j,k))
                    row |= 1<<(j*n+k)
        out.append(row)
    count_cube(out,26)


if __name__=="__main__":
    hostile()
    invisible()
