"""Check shared folded rows, separating characters, signed lifts and dense examples."""

from itertools import combinations, product
from random import Random

from pair_syndrome_pfaffians import direct_directions, folded_binary, pencil_matrices
from quaternary_binary_line import terminal_pair
from terminal_pfaffian_minors import bits, mul


def graph(n, edges):
    a = [[0]*n for _ in range(n)]
    for i,j in edges:
        a[i][j] = a[j][i] = 1
    return a


def pencil(a, labels):
    base,_ = terminal_pair(a,labels)
    f,g,h = ([z>>i & 1 for z in labels] for i in range(3))
    mats = pencil_matrices(base,f+[1],[b^(c<<1) for b,c in zip(g,h)]+[1])
    profiles = [row.index(0) if row.count(0)==1 else None for row in
                direct_directions(mats,len(labels),True)]
    ds = [folded_binary(mats,labels,t) for t in range(4)]
    u = [x^y^z for x,y,z in zip(f,g,h)]
    v = [x^y for x,y in zip(f,g)]
    for D,right in zip(ds[1:],([x^z for x,z in zip(f,h)],u,v)):
        assert all(D[i][j]^ds[0][i][j]==(f[i]&right[j])
                   for i in range(len(a)) for j in range(len(a)))
    return profiles,ds[0],f,u,v


def integer_det(mat):
    n = len(mat)
    a = [list(r) for r in mat]
    sign, den = 1,1
    for j in range(n-1):
        i = next((i for i in range(j,n) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j] = a[j],a[i]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                value = a[i][k]*pivot-a[i][j]*a[j][k]
                assert value%den==0
                a[i][k] = value//den
        den = pivot
    return sign*a[-1][-1] if n else 1


def bordered(D,f,v,mask):
    ids = list(bits(mask))
    return integer_det([[D[i][j] for j in ids]+[f[i]] for i in ids]+[[v[j] for j in ids]+[0]])


def solve(eqs,p,n):
    piv = {}
    for mask,rhs in eqs:
        row = [mask>>i&1 for i in range(n)]+[1,rhs]
        for j in range(n+1):
            if row[j]:
                k = row[j]
                if j not in piv:
                    piv[j] = [(x*pow(k,-1,p))%p for x in row]
                    break
                row = [(x-k*y)%p for x,y in zip(row,piv[j])]
        else:
            if row[-1]:
                return None
    z = [0]*(n+1)
    for j,row in reversed(sorted(piv.items())):
        z[j] = (row[-1]-sum(x*y for x,y in zip(row[j+1:],z[j+1:])))%p
    return z


def fit(profiles, p, n):
    # Coefficient enumeration supplies exactly the counterexample returned by
    # pinned determinant equivalence in the theorem, only on the small checks.
    equations = []
    for _ in range(n+3):
        z = solve(equations,p,n)
        if z is None:
            assert solve(equations,p,n) is None and len(equations)<=n+2
            return 'inconsistent'
        for s,t in enumerate(profiles):
            if t==0:
                return 'target'
            if t in (2,3) and (z[-1]+sum(z[i] for i in bits(s)))%p != t-2:
                equations.append((s,t-2))
                break
        else:
            return 'identity'
    raise AssertionError("counterexample loop exceeded dimension")


def families(m, triangle):
    n = 2*m+2
    old1,old2 = 2*m,2*m+1
    edges = [(2*i,j) for i in range(m) for j in [2*i+1,old1,old2]]
    if triangle:
        edges.append((old1,old2))
    return graph(n,edges),[2,0]*m+[4,7]


def dense_checks():
    comparisons = 0
    for m in range(1,5):
        for triangle in (False,True):
            a,labels = families(m,triangle)
            rows,*_ = pencil(a,labels)
            assert (0 in rows)==triangle
            for s,t in enumerate(rows):
                k = sum(((s>>(2*i))&1)-((s>>(2*i+1))&1) for i in range(m))
                assert t not in (2,3) or k==t-2
                comparisons += 1
            for pattern in range(1<<m):
                base = (1<<(2*m+1)) | sum(3<<(2*i) for i in bits(pattern))
                assert rows[base]==2
                for i in range(m):
                    toggle = 2*i+((pattern>>i)&1)
                    assert rows[base^(1<<toggle)]==3
        a = graph(m+2,list(combinations(range(m),2))+[(i,m+1) for i in range(m)]+[(m,m+1)])
        rows,*_ = pencil(a,[2]*m+[4,3])
        assert 0 not in rows
        for s,t in enumerate(rows):
            assert (t in (2,3)) == (s>>m==3)
            assert t not in (2,3) or t==2+((s & ((1<<m)-1)).bit_count()%2)
        nuisance = [(s,t-2) for s,t in enumerate(rows) if t in (2,3)]
        assert solve(nuisance,2,m+2) is not None
        if m>1:
            assert all(solve(nuisance,p,m+2) is None for p in (3,5,7))
    return comparisons


def master_standard(D,f,u,v):
    n = len(D)
    pivot = f.index(1)
    fmask = sum(x<<i for i,x in enumerate(f))
    cols = [1<<i for i in range(n)] + [sum(D[i][j]<<i for i in range(n)) |
            (u[j]<<n) | (v[j]<<(n+1)) for j in range(n)]
    cols += [1<<(n+1),1<<n,3<<n]

    def contract(c):
        if (c>>pivot)&1:
            c ^= fmask
        return ((c>>(pivot+1))<<pivot) | (c&((1<<pivot)-1))

    cols = list(map(contract,cols))
    basis = [j for j in range(n) if j!=pivot]+[2*n+1,2*n]
    assert [cols[j] for j in basis] == [1<<i for i in range(n+1)]
    return cols,basis


def field3_chart(cols, basis):
    """Try signed binary standard matrices; exhaustive support validation at small order."""
    rank = len(basis)
    names = list(range(len(cols)))
    base_set = set(basis)
    positions = [(i,j) for j in names if j not in base_set for i in bits(cols[j])]
    parent = list(range(rank+len(cols)))
    def root(i):
        while parent[i]!=i:
            i = parent[i]
        return i
    varying = []
    for i,j in positions:
        x,y = root(i),root(rank+j)
        if x!=y:
            parent[x] = y
        else:
            varying.append((i,j))
    init = [[(col>>i)&1 for col in cols] for i in range(rank)]
    bases = [(ids,integer_det([[row[i] for i in ids] for row in init])%2)
             for ids in combinations(names,rank)]
    for signs in product((1,-1),repeat=len(varying)):
        ternary = [list(r) for r in init]
        for (i,j),s in zip(varying,signs):
            ternary[i][j] = s
        if all(bool(integer_det([[row[i] for i in ids] for row in ternary])%3)==bool(bit)
               for ids,bit in bases):
            return ternary
    return None


def check_ternary(D,f,u,v,profiles):
    n = len(D)
    cols,basis = master_standard(D,f,u,v)
    M = field3_chart(cols,basis)
    if M is None:
        return False
    terminals = [[row[2*n+j] for row in M] for j in range(3)]
    for a,b in product((1,-1),repeat=2):
        if all((a*p+b*q-r)%3==0 for p,q,r in zip(*terminals)):
            break
    else:
        raise AssertionError("ternary triangle lost its dependence")
    extra = [(a*p-b*q)%3 for p,q in zip(*terminals[:2])]
    for s,t in enumerate(profiles):
        ids = [i+n*((s>>i)&1) for i in range(n)]
        minor = lambda col: integer_det([[row[i] for i in ids]+[c] for row,c in zip(M,col)])%3
        d3,d4 = minor(terminals[-1]),minor(extra)
        if t in (2,3):
            assert d3 and d4==(1 if t==2 else -1)*d3%3
        elif t==0:
            assert not d3 and d4
        else:
            assert not d3 and not d4
    return True


def chart_barriers():
    from terminal_signature_actions import (BORDERS, DUALS, PLANES, VECTORS, ZERO, augment,
                                           direction, signatures)
    # An explicit elementary signature transvection with any ordered indices.
    even = BORDERS[0]
    count = 0
    unit = lambda j: (1<<j,1<<j)
    def translated(word,mask):
        odd = 0
        for j in bits(mask):
            word = augment(word,odd,*unit(j))
            odd ^= 1
        assert odd==0
        return word
    for a,b in product(range(4),repeat=2):
        if a==b:
            continue
        shift = even[a]
        coord = even.index(even[a]^even[b])
        for vec in VECTORS:
            shifted = list(translated(vec,shift))
            shifted[0] ^= shifted[coord]
            expected = list(vec)
            expected[a] ^= expected[b]
            assert translated(tuple(shifted),shift)==tuple(expected)
            count += 1

    labels = [5,4,5,2,2,2]
    edges = [(0,1),(0,5),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(4,5)]
    vectors = signatures(graph(6,edges),labels)
    assert all(direction(v,s.bit_count()%2)!=0 for s,v in enumerate(vectors))
    nuisance = {k:[s for s,v in enumerate(vectors) if v!=ZERO and
                   v in (DUALS if s.bit_count()%2 else PLANES)[k]] for k in PLANES}
    assert list(map(len,nuisance.values())) == [16,30,10,20,20,10,4,10,16,20,10,30,5,5,9,5]
    nonsplits = 0
    for k,l in product(PLANES,repeat=2):
        if len(PLANES[k]&PLANES[l]) != 1:
            continue
        rows = [(s,0) for s in nuisance[k]]+[(s,1) for s in nuisance[l]]
        assert solve(rows,2,6) is None
        nonsplits += 1
    assert nonsplits == 96
    moments = 0
    for m in range(2,8):
        for p in (0,1):
            fiber = [s for s in range(1<<m) if s.bit_count()%2==p]
            for t in range((1<<m)-1):
                assert sum((t&s)==t for s in fiber) * (1<<t.bit_count()) == len(fiber)
                moments += 1
    return count,nonsplits,moments


def main():
    rng = Random(41289)
    subsets = mod4 = tertiary = 0
    outcomes = {}
    for n in range(3,8):
        for it in range(26):
            allowed = (2,3,4,5,6,7) if it%3 else tuple(range(1,8))
            while True:
                labels = [rng.choice(allowed) for _ in range(n)]
                if all(any((x&m).bit_count()%2 for x in labels) for m in range(1,8)):
                    break
            edges = [pair for pair in combinations(range(n),2) if rng.getrandbits(1)]
            profiles,D,f,u,v = pencil(graph(n,edges),labels)
            if n==3 and it<16:
                tertiary += check_ternary(D,f,u,v,profiles)
            masks = [rng.randrange(1<<n) for _ in range(5)]
            for s,t in enumerate(profiles):
                A,B = bordered(D,f,u,s),bordered(D,f,v,s)
                assert (A%2,B%2)==(int(t in (0,2)),int(t in (0,3)))
                H,K = (A^B)&1, (A&1) ^ mul(2,B&1)
                assert (H,K)=={0:(0,3),2:(1,1),3:(1,2)}.get(t,(0,0))
                for mask in masks:
                    b = (s&mask).bit_count()%2
                    eq = ((A-B) - ((-1)**b)*(A+B))%4==0
                    assert eq == (t!=0 and (t not in (2,3) or b==t-2))
                    mod4 += 1
                subsets += 1
            for p in (3,5,7):
                result = fit(profiles,p,n)
                assert result!='target' or 0 in profiles
                assert result!='identity' or 0 not in profiles
                if result=='inconsistent':
                    assert solve([(s,t-2) for s,t in enumerate(profiles) if t in (2,3)],p,n) is None
                outcomes[result] = outcomes.get(result,0)+1
    dense = dense_checks()
    transvections,nonsplits,moments = chart_barriers()
    print(f"{transvections} elementary matrix actions, {nonsplits} all-chart binary obstructions, "
          f"{moments} exact proper-subset parity moments")
    print(f"{subsets} folded coefficient pairs, {mod4} modulo-four character tests, "
          f"{tertiary} validated ternary charts, {dense} dense-clone supports, "
          f"learning outcomes {outcomes}")


if __name__ == '__main__':
    main()
