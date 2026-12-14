"""A common normal and cyclic binary or ternary bags from mixed equations.

No graph, matching, original edge labels or choice chart is supplied to solve.
Quadratics are Boolean zero equations given by sets of monomial masks.
"""
from itertools import combinations

from closed_public_products_below_the_last_degree import normal
from hidden_binary_literals_in_a_public_quadratic_span import (
    common,polar_space,preserving,product,wedge_masks)
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    restrict,transpose)
from recovering_independent_polar_components_from_mixed_rows import local_rows
from recovering_guarded_hole_menus_after_all_parities import (
    apply,basis,bits,plane,polar,solver,thin,units,values)


def wedge(n):
    pairs=wedge_masks(n)
    pos={e:i for i,e in enumerate(pairs)}
    def packed(a,b):
        return sum(1<<pos[x] for x in polar(product(a,b)))
    def unpack(mask):
        return {pairs[i.bit_length()-1] for i in bits(mask)}
    return packed,unpack


def compose(A,B):
    return [apply(A,b) for b in B]


def directions(n,F,log):
    """Take the images of the bracket and the quadratic map D -> D^2+D."""
    P=polar_space(n,F)
    A=[transpose(n,D) for D in preserving(n,P)]
    bracket=basis(x^y for D,E in combinations(A,2)
                  for x,y in zip(compose(D,E),compose(E,D)))
    square=basis(u^v for D in A for u,v in zip(D,compose(D,D)))
    W=basis(list(bracket)+list(square))
    log.append(("actions",n,len(P),len(A),len(bracket),len(square),len(W)))
    if len(W)<=1:
        return list(W)
    pack,unpack=wedge(n)
    cols=[pack(x,y) for x,y in combinations(W,2)]
    K=solver([normal(P,c) for c in cols])[1]
    live=None
    for k in K:
        pair=plane(unpack(apply(cols,k)))
        if not pair:
            return []
        a,b=pair
        other={a,b,a^b}
        live=other if live is None else live&other
        if not live:
            return []
    log.append(("intersect",len(K),len(live or [])))
    return sorted(live or [])


def cycle(n,F):
    """One ordered list of bags or None. Common eigenlines give the cycle."""
    P=polar_space(n,F)
    pack,_=wedge(n)
    J=sorted(common(n,preserving(n,P)))
    if len(J)<5 or len(basis(J))!=len(J):
        return
    edges={x:set() for x in J}
    for x,y in combinations(J,2):
        if not normal(P,pack(x,y)):
            edges[x].add(y)
            edges[y].add(x)
    if any(len(H)!=2 for H in edges.values()):
        return
    order=[J[0],min(edges[J[0]])]
    while len(order)<len(J):
        x,y=order[-2:]
        z,=edges[y]-{x}
        if z in order:
            return
        order.append(z)
    if order[0] not in edges[order[-1]]:
        return
    bags=[]
    private=[]
    shift=n*(n-1)//2
    for x,y in zip(order,order[1:]+order[:1]):
        # Find a common wedge neighbor modulo the two endpoints.
        K=solver([(normal(P,pack(u,x))<<shift)^normal(P,pack(u,y))
                  for u in units(n)])[1]
        if len(K)==2:
            bags.append([x,y])
        elif len(K)==3:
            z=next((v for v in K if v not in (x,y,x^y)),None)
            if not z:
                return
            private.append(z)
            bags.append([x,y,z])
        else:
            return
    if len(order)+len(private)==n and len(basis(order+private))==n:
        return bags


def table(n,F,log):
    bags=cycle(n,F)
    if not bags:
        return "outside",None
    relations=[local_rows(n,F,U) for U in bags]
    if len(thin(n,[g for H in relations for g in H]))!=len(thin(n,F)):
        return "outside",None
    log.append(("cycle",len(bags),n-len(bags)))
    # State is the first bit and the most recent endpoint bit.
    live={(a,a):{} for a in range(2)}
    for B,H in zip(bags,relations):
        sample=solver(transpose(n,B))[0]
        allowed=[i for i in range(1<<len(B)) if not values(H,sample(i))]
        new={}
        for i in allowed:
            a,b=i&1,(i>>1)&1
            for (start,last),prefix in live.items():
                if a==last and (B[1]!=bags[0][0] or b==start):
                    assignment=prefix.copy()
                    assignment.update({x:(i>>j)&1 for j,x in enumerate(B)})
                    new[start,b]=assignment
        live=new
    if not live:
        return "empty",None
    Y=next(iter(live.values()))
    word=sum(v<<j for j,v in enumerate(Y.values()))
    x=solver(transpose(n,list(Y)))[0](word)
    assert x is not None and not values(F,x)
    return "verified",x


def solve(n,rows):
    F=thin(n,list(map(set,rows)))
    log=[]
    Z=directions(n,F,log)
    for z in Z:
        pair=[]
        for a in (0,1):
            m,H,lift=restrict(n,F,[set(bits(z))^({0} if a else set())])
            status,x=table(m,H,log)
            log.append(("branch",z,a,status))
            if status=="verified":
                v=lift(x)
                assert not values(F,v)
                return "verified",v,log
            pair.append(status)
        if pair==["empty","empty"]:
            return "empty",None,log
    if n<=9:
        log.append(("short",n))
        for x in range(1<<n):
            if not values(F,x):
                return "verified",x,log
        return "empty",None,log
    return "outside",None,log
