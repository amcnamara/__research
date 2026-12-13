"""List bounded-rank functionals on a hidden binary base plus one filter.

An image guess constrains the row functional by linear equations. Fixed-rank
coverage uses the hidden product basis only in the proof. Small projections
can certify completeness directly even without this promise.
"""

from collections import Counter
from itertools import combinations
from random import Random

from closed_public_products_below_the_last_degree import indexbits, insert
from near_uniform_protected_syndromes_by_affine_sampling import Field
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import kernel
from recovering_a_binary_base_by_contracting_affine_identities import (
    acquire, evaluate, filtered, identities)
from semilinear_shift_grouping import solver


def apply(mask,columns):
    out = 0
    for i in indexbits(mask):
        out ^= columns[i]
    return out


def basis(vectors):
    pivots = {}
    for v in vectors:
        insert(pivots,v)
    return list(pivots.values())


def perpendiculars(r,t):
    """One orthogonal basis per t-dimensional subspace of r bits."""
    for p in combinations(range(r),t):
        places = [(i,j) for i,k in enumerate(p) for j in range(k) if j not in p]
        for x in range(1<<len(places)):
            rows = [1<<i for i in p]
            for h in indexbits(x):
                i,j = places[h]
                rows[i] |= 1<<j
            yield kernel(r,rows)


def prepare(n,F):
    m,syzygies = identities(n,F)
    S = [tuple((s>>(m*j))&((1<<m)-1) for j in range(n+1)) for s in syzygies]
    terms = {x:i for i,x in enumerate(sorted(set().union(*F)))}
    _,deps = solver([sum(1<<terms[x] for x in f) for f in F])
    return S,list(deps)


def image_rank(mu,S):
    return len(basis(sum(((f&mu).bit_count()%2)<<i for i,f in enumerate(s))
                     for s in S))


def projections(n,m,t,shortcut):
    if shortcut:
        rng = Random(0)
        yield "trial",[rng.getrandbits(n+1) for _ in range(t+2)]
    q = 4
    while q<=n*(m+1)*(1<<t):
        q *= 4
    if 1<<(n+1)<=q:
        yield "identity",[1<<i for i in range(n+1)]
        return
    field = Field(q)
    for a in range(q):
        powers = list(field.powers(a,n+1))
        yield "field",[sum(((x>>j)&1)<<i for i,x in enumerate(powers))
                       for j in range(field.width)]


def masks(n,rows,t=2,*,shortcut=True):
    """Return nonzero masks and projection statistics. The rank cap t is fixed."""
    if n<0 or t<0:
        raise ValueError("negative dimension or rank")
    t = min(t,n+1)
    F = tuple(map(frozenset,rows))
    m = len(F)
    S,deps = prepare(n,F)
    cap = 2+t*(t+1)//2
    log = []
    seen = set()
    result = []
    for name,projection in projections(n,m,t,shortcut):
        cache = {}
        stats = Counter()
        for tests in perpendiculars(len(projection),t):
            constraints = list(deps)
            for h in tests:
                w = apply(h,projection)
                if w not in cache:
                    cache[w] = basis(apply(w,s) for s in S)
                constraints.extend(cache[w])
            subspace = kernel(m,constraints)
            stats[len(subspace)] += 1
            if len(subspace)>cap:
                continue
            for i in range(1,1<<len(subspace)):
                y = apply(i,subspace)
                if y not in seen:
                    seen.add(y)
                    if image_rank(y,S)<=t:
                        result.append(y)
        log.append((name,len(projection),dict(stats)))
        if max(stats)<=cap:
            break
    return sorted(result),log


def hits(n,F,candidates):
    """Try each public split and retain only actual zeros of all the equations."""
    for y in candidates:
        j = y.bit_length()-1
        base = [f^F[j] if y>>i&1 else f for i,f in enumerate(F) if i!=j]
        z,_ = filtered(n,base,F[j])
        if z is not None and not any(evaluate(f,z) for f in F):
            yield y,z


def read(clauses,t=2):
    clauses = tuple(clauses)
    parsed = acquire(clauses)
    if parsed is None:
        return None,[],[]
    n,F,expand,_,_ = parsed
    C,log = masks(n,F,t)
    for _,z in hits(n,F,C):
        word = expand(z)
        if not all(any(word[abs(l)]==int(l>0) for l in c) for c in clauses):
            raise ArithmeticError("failed original signed input")
        return word,C,log
    return None,C,log


def controls():
    from separating_a_public_filter_by_cubic_pfaffian_consequences import five
    from testing_two_minors_on_mixed_public_equations import marked
    for n,F,witness in [(5,five(),7),(10,marked(4,2),4)]:
        assert masks(n,F,1)[0]==[]
        C,log = masks(n,F)
        assert C==[(1<<len(F))-1]
        assert log==[("trial",4,{0:34,1:1})]
        assert list(hits(n,F,C))==[(C[0],witness)]
        print("n, rows, planes, masks, witness",n,len(F),log,C,witness)


if __name__=="__main__":
    controls()
