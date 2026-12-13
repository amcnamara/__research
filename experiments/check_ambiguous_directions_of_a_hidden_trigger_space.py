"""Compare contractions, nuisance coordinates and the active-slice promise."""

from itertools import combinations
from random import Random

from affine_switches_in_a_public_monomial_order import mix
from growing_product_conditions_with_a_hidden_free_choice import linear_chart
from receiving_every_projected_mask_on_the_signed_clauses import words
from recovering_public_patterns_for_hidden_trigger_products import (
    algebra,apply,basis,common,commutant,directions,exterior_trace,guesses,
    patterns,polar_space,polars,preserving,radical,solve,solver,transpose,units)


def affine_span(P,a):
    return [p<<1 | ((a>>i)&1) for i,p in enumerate(P)]


def has_pattern(n,F,truth):
    find,_ = solver(truth)
    log = {}
    for P,a in guesses(n,F,log):
        if len(P)==len(truth) and all(find(w) is not None for w in affine_span(P,a)):
            return log
    raise AssertionError((n,F,truth,log))


def ambiguities():
    # At this chart a bare commutant search misses the target completely.
    n = 7
    x,y,a,b,c,u,v = units(n)
    G = [{x|a},{a},{x|b},{y|b},{b|c}]+[{x|z,z} for z in (u,v)]+[{y|z} for z in (u,v)]
    F = linear_chart(n,G,0)
    rows = mix(n,Random(0))
    P = [r>>1 for r in rows[:2]]
    target = 1^(rows[0]&1)^((rows[1]&1)<<1)
    B = list(polars(n,F))
    locate,_ = solver(P)
    def correct(d):
        cols = basis(apply(Q,d) for Q in B)
        return len(cols)==2 and all(locate(f) is not None for f in cols)
    A = algebra(n,[transpose(n,X) for X in preserving(n,polar_space(n,F))])
    assert not any(correct(d) for d in common(n,commutant(n,A)))
    report = {}
    hits = [(len(report["layers"]),d) for d in directions(n,F,report) if correct(d)]
    assert hits and min(k for k,_ in hits)==2
    log = []
    assert patterns(n,F,B,P,log)==[target] and log==[(2,[3,2],1)]
    has_pattern(n,F,affine_span(P,target))
    print("ambiguous",report,hits,"affine",P,target,log)


def cascading(count):
    # d_0=0, d_i=x d_(i-1). Each restriction loses just one accessible nuisance.
    n = 1+count+2
    x,*ds = units(1+count)
    F = [{ds[0]}]+[{b,a|x} for a,b in zip(ds,ds[1:])]
    F += [{z,z|x} for z in units(n)[-2:]]
    E = linear_chart(n,F,94)
    row = mix(n,Random(94))[0]
    log = []
    p = patterns(n,E,list(polars(n,E)),[row>>1],log)
    assert p==[1^(row&1)] and log==[(1,list(range(count+2,1,-1)),1)]
    has_pattern(n,E,[row^1])
    print("cascading",count,log)


def trace_check():
    # Four equal copies. Ordinary trace and the second exterior trace both vanish.
    X,Y,Z = [[a<<(2*i) for i in range(4) for a in row]
             for row in ([1,0],[2,0],[0,2])]
    J,dims = radical(8,[X,Y,Z])
    assert dims==[3,3,1,1] and J==[Y]
    rng = Random(1117)
    for n in range(1,8):
        for _ in range(8):
            M = [rng.getrandbits(n) for _ in range(n)]
            for r in range(1,n+1):
                minors = 0
                for I in combinations(range(n),r):
                    mask = sum(1<<i for i in I)
                    minors += len(basis(M[i]&mask for i in I))==r
                assert minors%2==exterior_trace(M,r)
    print("radical",dims,"principal minor tests",8*sum(range(1,8)))


def random_checks():
    rng = Random(2198321)
    depth = {}
    for i in range(120):
        k,h = rng.randrange(2,6),rng.randrange(2,5)
        p = rng.randrange(1,k+1)
        a = rng.getrandbits(p)
        n = k+h
        terms = [0]+units(k)+[x|y for x,y in combinations(units(k),2)]
        F = [{t for t in terms if rng.randrange(2)} for _ in range(rng.randrange(9))]
        for z in units(n)[k:]:
            F.extend({z|x}^({z} if a&x else set()) for x in units(p))
        seed = rng.randrange(10**8)
        G = linear_chart(n,F,seed)
        rows = mix(n,Random(seed))
        truth = [w^((a>>j)&1) for j,w in enumerate(rows[:p])]
        # Invertible row operations and dependencies hide the product coordinates.
        for _ in range(4*len(G)):
            u,v = rng.sample(range(len(G)),2)
            G[u] ^= G[v]
        G += [set(),G[0]^G[-1]]
        log = has_pattern(n,G,truth)
        layer = len(log["layers"])
        depth[layer] = depth.get(layer,0)+1
    print("pattern recovered by layer",depth)


def inactive():
    # Both columns of controls must vanish. All genuine words are outside the slice.
    F = [{0,3,12,48}]+[{z|x} for z in [64,128] for x in units(6)]
    truth = words(8,F)
    x,log = solve(8,F)
    assert x is None and len(truth)==28 and all(t<64 for t in truth)
    assert log["algebra"][:2]==(26,40)
    print("inactive only",len(truth),log["algebra"],log["trials"])


if __name__=="__main__":
    trace_check()
    ambiguities()
    cascading(6)
    random_checks()
    inactive()
