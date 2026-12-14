"""A prescribed translation in a nested quadratic system.

H is a supplied list of affine equations cutting out the affine hull of
solutions on the active side. H[0] = g+1, with g the active flag. The
quadratic rows R vanish on the parent. No solution at either side is an
argument. Small exhaustive tests below score the quotient independently.
"""
from itertools import combinations, product

from finding_a_public_retraction_from_an_enlarged_space_of_forms import (
    basis, degree, evaluate, kernel, limited, low, polars, restrict,
    solve as earlier, solver, units)
from repairing_private_pairs_on_a_common_quadratic_space import (
    acquire, add, apply, encode, linear_chart, local_row, mixed, values)


def linear(f):
    return sum(t for t in f if t.bit_count()==1)


def zero_on_hull(n,F,H,v):
    """Check the affine differences on a basis of the active flat."""
    if not (linear(H[0])&v).bit_count()%2:
        return False
    view = restrict(n,[],H)
    if view is None:
        return False
    r,_,lift = view
    return all(values(F,lift(u)^v)==values(F,lift(u)) for u in [0]+units(r))


def quotient(n,F,H):
    """Eliminate T intersect D before solving the remaining shift equation."""
    if not H or degree(H[0])!=1 or any(degree(h)>1 for h in H):
        raise ValueError("nonconstant first flag and affine hull required")
    data = restrict(n,[],H)
    if data is None:
        return
    Q = list(map(linear,H))
    a = data[2](0)
    D = kernel(n,Q)
    tests = [apply(B,d) for B in polars(n,F) for d in D]
    T = kernel(n,tests)
    p = next((v for v in T if (v&Q[0]).bit_count()%2),None)
    if not p:
        return
    N = kernel(n,tests+Q)
    W = kernel(n,tests+[Q[0]])
    from closed_public_products_below_the_last_degree import insert
    span = {}
    for v in N:
        insert(span,v)
    E = [v for v in W if insert(span,v) is not None]
    delta = [values(F,a^v)^values(F,a) for v in N]
    inverse,null = solver(delta)
    G = []
    for mask in kernel(len(F),delta):
        f = add(F,mask)
        row = local_row(f,a^p,E)
        if evaluate(f,a):
            row ^= {0}
        if row:
            G.append(row)

    def lift(x):
        v = p^apply(E,x)
        coeff = inverse(values(F,a^v)^values(F,a))
        if coeff is None:
            raise ValueError("not a solution of the projected equations")
        v ^= apply(N,coeff)
        assert zero_on_hull(n,F,H,v)
        return v

    return len(E),G,lift,(len(D),len(T),len(N),len(null))


def instance(C,clique=True):
    """Separate occurrences of each positive variable by affine agreements."""
    copies = units(1+3*len(C))[1:]
    last = {}
    E = []
    X = []
    for j,row in enumerate(C):
        assert len(set(row))==len(row)==3
        tri = copies[3*j:3*j+3]
        X += [{a|b} for a,b in combinations(tri,2)]
        E.append({0,*tri})
        for name,x in zip(row,tri):
            if name in last:
                E.append({x,last[name]})
            last[name] = x
    nz = 1+len(copies)
    n = nz+len(E)
    gates = [{(t or 1)|c for t in L}^({c} if 0 in L else set())
             for L,c in zip(E,units(n)[nz:])]
    if clique:
        gates += [{c|d} for c,d in combinations(units(n)[nz:],2)]
    return n,X+[{1|x} for x in copies]+gates,[{0,1}]+[{x} for x in copies]


def small_shift(n,F,H):
    """Exhaustion only on the small scoring systems."""
    # The replicated gate inputs already present their full quadratic space.
    G = low(n,F) if n<=12 else F
    assert len(G)==len(F)
    r,rows,lift,record = quotient(n,G,H)
    assert r<=12
    shifts = [lift(x) for x in range(1<<r) if not values(rows,x)]
    assert all(zero_on_hull(n,F,H,v) for v in shifts)
    return record,r,shifts


def supplied(C,seed,clique=True):
    n,F,H = instance(C,clique)
    return n,mixed(n,F,seed),linear_chart(n,H,seed)


def public_hull(H,names):
    """Print the extra input H in signed-primary coordinates."""
    pos = {name:1<<i for i,name in enumerate(sorted(map(abs,names)))}
    given = []
    for h in H:
        k = {0} if 0 in h else set()
        for i,t in enumerate(units(len(names))):
            if t in h:
                k ^= {pos[abs(names[i])]}
                if names[i]<0:
                    k ^= {0}
        given.append(k)
    return given


def direct(n,R,H):
    from pinning_maximal_classes_of_affinely_hidden_binary_clauses import decide
    d,A,l = restrict(n,R,H)
    status,x,*_ = decide(d,A)
    assert status=="verified"
    return l(x)


def signed(C,seed,sign):
    n,F,H = supplied(C,seed)
    triples,_,names = encode(n,F,sign,seed,with_primary=True)
    H = public_hull(H,names)
    dim,R,expand,_,_ = acquire(triples)
    assert n==dim
    record,r,S = small_shift(dim,R,H)
    a = direct(n,R,H)
    if n<=12:
        status,x,log = earlier(dim,R)
        assert status=="verified"
    else:
        x,log = a,["active"]
    word = expand(x)
    assert all(any(word[abs(i)]==int(i>0) for i in row) for row in triples)
    # A computed active point works too, even in a negative shift instance.
    assert not values(R,a)
    print("signed",n,sign,len(triples),record,r,len(S),x,log[0],flush=True)
    return triples,word,len(S)


YES = ((1,2,3),(2,3,4))
NO = tuple(combinations((1,2,3,4),3))



def sixteen(seed=37):
    F=[{0,768,192,3,48,12},{1025},{2052},{33792},{34816},{32769},{32770},
       {32772},{32776},{32800,33280,36864,32832,32896},{4160,4608,5120,6144,4224},
       {40960,32800,32832,32896,32784},{8704,8224,8256,8192,9216,10240,8208},
       {32800,33024,49152},{16416,16896,16512,18432,17408}]
    z=1<<15
    H=[{t^z for t in f} for f in F if all(t&z for t in f)]
    H=[{0,z}]+H
    return mixed(16,F,seed),linear_chart(16,H,seed)

def twenty(n=20,seed=37):
    z,a,b = units(n)[-3:]
    P = units(n)
    E = P[:8:2]
    C = P[n-8:n-3]
    F = [{0}|{3<<(2*j) for j in range((n-8)//2)}]
    F += [{u|c} for u,c in zip(P[:n-8:2],C)]
    F += [{z|x} for x in C[:4]+P[:8]]
    F += [{z|a,z|b},{a|c for c in C},{b|c for c in E}]
    H = [{z,0}]+[{x} for x in C[:4]+P[:8]]+[{a,b}]
    return mixed(n,F,seed),linear_chart(n,H,seed)


def other_twenty(seed=37):
    F=[{0,768,192,3072,3,48,12},{4097},{8196},{16400},{528384},{532480},
       {540672},{524289},{524290},{524292},{524296},{524304},{524320},
       {524800,525312,526336,557056},{33280,36864,40960,49152},
       {524352,524800,524416,589824},{65600,66048,67584,65664,66560,65536,69632,73728,81920},
       {524352,524544,524288,524800,525312,655360},{135168,139264,147456},
       {524544,524800,786432,526336,525312},{262208,262400,262144,264192,263168,266240,270336,278528}]
    z=1<<19
    H=[{t^z for t in f} for f in F if all(t&z for t in f)]
    H=[{0,z}]+H
    return mixed(20,F,seed),linear_chart(20,H,seed)

def contracted_flat(n,G):
    """Test when the distinguished polar and the common radical of the rest
    give an affine flat on which every output is identically zero."""
    from separating_one_mixed_quadratic_by_polar_minors import split
    q = split(n,G)
    if q is None:
        return
    A,f,_ = q
    D = kernel(n,[v for B in polars(n,A) for v in B])
    M, = polars(n,[f])
    U = basis(apply(M,d) for d in D)
    J = kernel(n,U)
    restrictions = []
    for g,B in zip(G,polars(n,G)):
        for d in J:
            t = apply(B,d)
            if any((t&y).bit_count()%2 for y in J):
                return
            r = {x for x in units(n) if x&t}
            if evaluate(g,d)^(0 in g):
                r ^= {0}
            if r:
                restrictions.append(r)
    v = restrict(n,[],restrictions)
    if v is not None:
        x = v[2](0)
        if not values(G,x):
            return x

def check_static(n,F):
    """Finite truth tables against all static products, with zero slack."""
    from choosing_an_affine_retraction_of_mixed_public_equations import insert,product_term
    assert n<=11
    points = [y for y in range(1<<n) if not values(F,y)]
    known,seen = {},{}
    count = 0
    for d in range(n+1):
        for t in range(1<<n):
            if t.bit_count()==d:
                count += 1
                insert(seen,sum(1<<i for i,y in enumerate(points) if y&t==t))
            for f in F:
                if t.bit_count()+degree(f)==d:
                    insert(known,sum(1<<z for z in product_term(f,t)))
        assert len(known)+len(seen)==count
    return len(points)


def controls():
    from separating_one_mixed_quadratic_by_polar_minors import split
    from filtering_a_hidden_binary_system_by_one_more_quadratic import filtered
    for n,(F,H),expect in [(16,sixteen(),14),(20,twenty(),464),
                            (20,other_twenty(),144)]:
        d,A,l = restrict(n,F,H)
        Y = [l(x) for x in range(1<<d) if not values(A,x)]
        assert len(basis(x^Y[0] for x in Y))==d
        for tag,R in [("raw",F),("low",low(n,F))]:
            r,G,lift,stats = quotient(n,R,H)
            assert limited(r,G,1) is None
            base,q,m = split(r,G)
            old = filtered(r,base,q)[0]
            nested = earlier(r,G)[1]
            assert (old is None)==(nested is None)==(n==20)
            x = contracted_flat(r,G)
            v = lift(x)
            assert zero_on_hull(n,F,H,v)
            assert all(not values(F,y^v) for y in Y)
            total = sum(not values(G,u) for u in range(1<<r))<<stats[-1]
            assert total==expect
            print("translation",tag,n,len(Y),stats,r,m,old,nested,x,v,total,flush=True)


def scores():
    for C in (YES,NO):
        expected = sum(all(sum(w[i-1] for i in row)==1 for row in C)
                       for w in product((0,1),repeat=4))
        for clique in (False,True):
            n,F,H = supplied(C,37,clique)
            record,r,S = small_shift(n,F,H)
            assert len(S)==expected and record[2]==(0 if clique else record[0])
            assert record[-1]==(0 if clique else record[0])
            assert not values(F,direct(n,F,H))
            print("primary",n,clique,record,r,len(S),len(S)<<record[-1],flush=True)
        if C==YES:
            print("static",check_static(n,F))
            n,A,H = instance(C)
            # Order of pins in the original revealed chart is used only for scoring.
            pins = [1]+units(n)[7:]+units(n)[1:7]
            for j in range(1,len(pins)+1):
                m,B,_ = restrict(n,A,[{h} for h in pins[:j]])
                assert check_static(m,B)
        for sign in (0,1):
            _,_,found = signed(C,37,sign)
            assert found==expected


if __name__=="__main__":
    controls()
    scores()
