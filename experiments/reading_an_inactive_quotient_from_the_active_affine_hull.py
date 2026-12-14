"""Use differences along the active hull to expose an inactive quotient.

There is no equality, graph or candidate hyperplane supplied to solve().
"""
from choosing_an_affine_retraction_of_mixed_public_equations import (
    bits,differ,insert,low,normal,product_term,restrict,terms)
from choosing_a_public_normal_before_solving_for_the_translation import normals
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import decide
from repairing_private_pairs_on_a_common_quadratic_space import (
    add,apply,complement,kernel,local_row,polars,solver,units,values)
from solving_one_prescribed_translation_on_nested_public_flags import linear


def active_hull(n,R,g):
    """Affine h vanishes on g=1 exactly when gh vanishes on the parent."""
    pos = {t:i for i,t in enumerate(terms(n,2))}
    def pack(f):
        return sum(1<<pos[t] for t in f)
    span = {}
    for f in R:
        insert(span,pack(f))
    cols = [normal(span,pack(product_term(g,t))) for t in [0]+units(n)]
    return [g^{0}]+[set(bits(c>>1))^({0} if c&1 else set()) for c in solver(cols)[1]]


def project(n,R,g):
    H = active_hull(n,R,g)
    if restrict(n,[],H) is None:
        return
    view = restrict(n,R,[g])
    if view is None:
        return
    m,F,lift = view
    D = kernel(n,[linear(h) for h in H])
    inv,_ = solver([lift(t)^lift(0) for t in units(m)])
    Z = [inv(t) for t in D]
    def tag(f):
        a = 0
        for d in Z:
            u = differ(f,d)
            a = (a<<(m+1)) | (2*linear(u)) | (0 in u)
        return a
    B = [add(F,c) for c in solver([tag(f) for f in F])[1]]
    # Common periods. On the common polar radical all differences are constant.
    rad = kernel(m,[row for M in polars(m,B) for row in M])
    W = [apply(rad,c) for c in solver([values(B,x)^values(B,0) for x in rad])[1]]
    if any((x&apply(M,y)).bit_count()%2 for M in polars(m,F) for x in W for y in W):
        return
    J = complement(m,W)
    status,t,_ = decide(len(J),[local_row(f,0,J) for f in B])
    if status!="verified":
        return
    a = apply(J,t)
    right = values(F,a)
    b = solver([values(F,a^w)^right for w in W])[0](right)
    if b is None:
        return
    x = lift(a^apply(W,b))
    assert values(R,x)==0
    return x,(len(D),len(W),len(J))


def solve(n,F):
    R = low(n,F)
    for label in normals(n,R):
        ans = project(n,R,set(label))
        if ans is not None:
            x,stats = ans
            assert not values(F,x)
            return x,label,stats


def control(rows):
    from solving_one_prescribed_translation_on_nested_public_flags import instance
    n,F,H = instance(rows,False)
    F += [{1|c for c in units(n)[len(H):]}]
    return n,F


if __name__=="__main__":
    from itertools import combinations
    from repairing_private_pairs_on_a_common_quadratic_space import mixed,linear_chart
    from solving_one_prescribed_translation_on_nested_public_flags import quotient,contracted_flat
    from check_one_unresolved_normal_on_ordered_public_equations import knot,encode,acquire
    for rows in [[(1,2,3)]*k for k in (2,3,4)]+[list(combinations(range(4),3))]:
        n,F = control(rows)
        G = mixed(n,F,37)
        R = low(n,G)
        g = linear_chart(n,[{1}],37)[0]
        labels = normals(n,R)
        assert tuple(sorted(g)) in labels
        ans = project(n,R,g)
        assert ans is not None and ans[1]==(n-len(rows)*3-2,n-len(rows)*3-1,len(rows)*3)
        print("parity",n,len(R),len(labels),ans,flush=True)
        # No label supplied on this call.
        assert solve(n,G) is not None
    def compare(n,F):
        R = low(n,F)
        g, = normals(n,R)
        H = active_hull(n,R,set(g))
        k,G,lift,stats = quotient(n,R,H)
        a = contracted_flat(k,G)
        print("alternative",n,k,stats,lift(a) if a is not None else None,project(n,R,set(g)),flush=True)
    for params in [(70,2,3,3),(8,2,3,4),(62,3,3,4)]:
        n,F = knot(*params)
        G = mixed(n,F,37)
        compare(n,G)
        if n==17:
            for sign in (0,1):
                k,A,*_ = acquire(encode(n,G,sign,13,preserve=True)[0])
                compare(k,A)
