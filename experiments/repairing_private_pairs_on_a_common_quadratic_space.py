"""Find all independent private quadratic repairs in a public Boolean system.

The input is a list of quadratics with arbitrary constants, linear terms and
dependencies. Each row is a set of square-free monomials, stored as bit masks.
All matrices are row lists unless used as columns in apply() or solver().
"""
from itertools import combinations
from random import Random

from choosing_an_affine_retraction_of_mixed_public_equations import solve as affine
from obtaining_public_pins_for_linked_six_bit_quadrics import (
    add, dot, local_row, primary)
from recovering_public_patterns_for_hidden_trigger_products import (
    acquire, apply, basis, common, evaluate, insert, kernel, pack, polars,
    radical, solve as patterns, solver, times, transpose, units, unpack)
from testing_affine_identities_when_the_mixed_polar_has_rank_two import (
    encode, linear_chart)


def values(F,x):
    return sum(evaluate(f,x)<<i for i,f in enumerate(F))


def complement(n,S):
    piv = {}
    for v in S:
        insert(piv,v)
    return [v for v in units(n) if insert(piv,v) is not None]


def adjoints(n,P):
    """First components of adjoints on a radical-free space."""
    cols = n*n
    tests = ((B[j]<<(n*i))^(B[i]<<(cols+n*j))
             for B in P for i in range(n) for j in range(n))
    return [transpose(n,unpack(n,u)) for u in kernel(2*cols,tests)]


def blocks(n,A,log):
    """Lift individual primitive central idempotents modulo the radical."""
    J,_ = radical(n,A)
    piv = {}
    for X in J:
        insert(piv,pack(n,X))
    reps = [X for X in A if insert(piv,pack(n,X)) is not None]
    packed = [pack(n,X) for X in reps]
    coord,_ = solver([pack(n,X) for X in J]+packed)
    r = len(reps)
    table = [[coord(pack(n,times(X,Y)))>>len(J) for Y in reps] for X in reps]

    def mul(a,b):
        return apply([apply(row,b) for row in table],a)

    Z = kernel(r,(eq for i in range(r) for eq in transpose(
        r,[table[i][j]^table[j][i] for j in range(r)])))
    D = [apply(Z,c) for c in kernel(
        len(Z),transpose(r,[mul(z,z)^z for z in Z]))]
    coord,_ = solver(D)
    actions = [transpose(len(D),[coord(mul(x,y)) for y in D]) for x in D]
    log["algebra"] = len(A),len(J),len(Z),len(D)
    for c in common(len(D),actions):
        X = unpack(n,apply(packed,apply(D,c)))
        t = 1
        while t<n:
            X = times(X,X)
            t *= 2
        assert any(X) and times(X,X)==X
        yield X


def labels(n,P,log):
    """Find all nonzero output lines supporting an orthogonal plane."""
    N = kernel(n,(r for B in P for r in B))
    C = complement(n,N)
    r = len(C)
    log["common_radical"] = len(N)
    if not r:
        return []
    Q = [[apply(transpose(n,C),apply(B,x)) for x in C] for B in P]
    seen = set()
    for X in blocks(r,adjoints(r,Q),log):
        image = basis(y for x in basis(transpose(r,X))
                      for y in transpose(r,[apply(B,x) for B in Q]))
        if len(image)==1:
            seen.add(image[0])
    return sorted(seen)


def repair(n,F,P,b):
    """Test the actual lower terms, including translations in the radical."""
    H = kernel(len(P),[b])
    S = kernel(n,(apply(rows,h) for rows in zip(*P) for h in H))
    _,relations = solver([values(F,x)^values(F,0) for x in S]+[b])
    K = [apply(S,c&((1<<len(S))-1)) for c in relations]
    B = P[b.bit_length()-1]
    for u,v in combinations(K,2):
        if dot(apply(B,u),v):
            return u,v


def reduce_pairs(n,F):
    """One simultaneous elimination. Lift works on every residual solution."""
    F = tuple(map(frozenset,F))
    if n<0 or any(t<0 or t.bit_length()>n or t.bit_count()>2 for f in F for t in f):
        raise ValueError("Boolean quadratics expected")
    log = {}
    P = list(polars(n,F))
    log["labels"] = labels(n,P,log)
    good = log["good"] = {}
    piv = {}
    B = []
    for b in log["labels"]:
        pair = repair(n,F,P,b)
        if pair:
            good[b] = pair
            if insert(piv,b) is not None:
                B.append(b)
    C = kernel(n,(apply(M,d) for b in B for d in good[b] for M in P))
    assert len(C)==n-2*len(B)
    G = [local_row(add(F,h),0,C) for h in kernel(len(F),B)]
    position,_ = solver(B)
    log["basis"] = B
    log["complement"] = C

    def lift(y):
        x = apply(C,y)
        bits = position(values(F,x))
        if bits is None:
            raise ValueError("not a solution of the remaining rows")
        for i,b in enumerate(B):
            u,v = good[b]
            s = int(values(F,v)==values(F,0))
            t = ((bits>>i)&1)^(s & int(values(F,u)!=values(F,0)))
            x ^= (s*u)^(t*v)
        if values(F,x):
            raise ArithmeticError("failed public repair")
        return x
    return len(C),G,lift,log


def solve(n,F):
    """Peel to the first quotient with no usable pairs, then try affine folds."""
    stages = []
    lifts = []
    while F:
        r,G,lift,stage = reduce_pairs(n,F)
        stages.append(stage)
        if not stage["basis"]:
            break
        lifts.append(lift)
        n,F = r,G
    status,x,trace = affine(n,F)
    if status=="verified":
        for lift in reversed(lifts):
            x = lift(x)
    return status,x,{"stages":stages,"residual":(n,len(F),trace)}


def read(rows):
    rows = tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,{}
    data = acquire(rows)
    if data is None:
        return "outside",None,{}
    n,F,expand,_,_ = data
    status,x,log = solve(n,F)
    if status!="verified":
        return status,None,log
    word = expand(x)
    if (set(word)!={abs(i) for row in rows for i in row}
            or not all(any(word[abs(i)]==int(i>0) for i in row) for row in rows)):
        return "outside",None,log
    log["primary"] = x
    return status,word,log


def shared(k):
    return [{3<<(2*k+2*i),0}|{(1<<j)|(1<<(k+(j+i)%k)) for j in range(k)}
            for i in range(k)]


def mixed(n,F,seed):
    rng = Random(seed)
    F = linear_chart(n,F,seed)
    for _ in range(30):
        i,j = rng.sample(range(len(F)),2)
        F[i] ^= F[j]
    return F

def family(k,bad):
    # The same polar in both cases. Intersect with an impossible corner on NO.
    return shared(k)+[{0,1},{0,2},{3}^(set() if bad else {0})]


def trial(k,seed,sign,bad=None):
    n = 4*k
    F = mixed(n,shared(k) if bad is None else family(k,bad),seed)
    rows,_ = encode(n,F,sign,seed,preserve=True)
    status,word,log = read(rows)
    sizes = [len(d["basis"]) for d in log["stages"]]
    assert sizes[0]==k
    assert status==("empty" if bad else "verified")
    if bad is None:
        from choosing_an_affine_retraction_of_mixed_public_equations import read as prior
        assert prior(rows)[0]=="outside"
    print("signed",n,seed,sign,bad,len(rows),status,len(word or []),
          log.get("primary"),sizes,flush=True)
    return rows,word


def compare(n,F):
    # Evaluate every translation of the input on every point (small tests).
    val = [values(F,x) for x in range(1<<n)]
    good = set()
    labels = set()
    diffs = [[v^val[x^u] for x,v in enumerate(val)] for u in range(1<<n)]
    for u,v in combinations(range(1,1<<n),2):
        b = diffs[u][v]^diffs[u][0]
        if not b:
            continue
        if all(set(diffs[w])=={diffs[w][0],b^diffs[w][0]} for w in (u,v)):
            labels.add(b)
            if all(diffs[w][0] in (0,b) for w in (u,v)):
                good.add(b)
    r,G,lift,log = reduce_pairs(n,F)
    assert set(log["labels"])==labels and set(log["good"])==good
    roots = [x for x in range(1<<r) if not values(G,x)]
    assert bool(roots)==(0 in val)
    assert all(not val[lift(x)] for x in roots)
    return len(roots)


def checks():
    for n,F,expected in [(4,[{3},{1,12}],{2}),
                         (5,[{3},{1,12,16}],{1,2}),
                         (6,[{3,48},{12,48}],{1,2,3})]:
        compare(n,F)
        assert set(reduce_pairs(n,F)[3]["good"])==expected
    rng = Random(3004)
    size = 0
    for i in range(300):
        n = 2+i%5
        terms = [j for j in range(1<<n) if j.bit_count()<=2]
        F = [{j for j in terms if rng.randrange(4)==0} for _ in range(1+i%4)]
        if i%7==0:
            F += [F[0],add(F,(1<<len(F))-1)]
        size += compare(n,F)
    print("random systems, residual lifts",300,size)
    for k in (3,4,5,6):
        n = 4*k
        F = mixed(n,shared(k),37)
        direct = ((1<<(2*k))-1)<<(2*k)
        assert not values(shared(k),direct)
        status,x,log = solve(n,F)
        assert status=="verified" and not values(F,x)
        assert len(log["stages"][0]["basis"])==k
        if k<=4:
            assert affine(n,F)[0]=="outside"
            assert primary(n,F)[0] is patterns(n,F)[0] is None
        print("shared",n,direct,x,log["stages"][0]["algebra"])
    for k in (3,5,9):
        # At each step only the first remaining pair has no earlier tail.
        F = [{0,3<<(2*i)}^({4<<(2*i)} if i+1<k else set()) for i in range(k)]
        F = mixed(2*k,F,317)
        status,x,log = solve(2*k,F)
        assert status=="verified" and not values(F,x)
        sizes = [len(s["basis"]) for s in log["stages"]]
        assert sizes==[1]*k
        print("successive",2*k,x,sizes,flush=True)


if __name__=="__main__":
    from obtaining_public_pins_for_linked_six_bit_quadrics import original
    from reading_switch_witnesses_at_the_actual_public_address_rows import packet
    checks()
    tiny = packet()
    for k in (3,4):
        for sign in (0,1):
            rows,word = trial(k,37,sign)
            original(rows,word,sign,tiny if k==3 else None)
            rows,word = trial(k,37,sign,False)
            original(rows,word,sign)
            trial(k,37,sign,True)
