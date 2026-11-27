"""Multilinear ideal-product containment and torus degeneration of Grassmann centers."""
from itertools import combinations, product
from random import Random

from paired_grassmann_weights import orthogonal_basis, subspaces


def pivots(vectors):
    base = {}
    for x in vectors:
        while x:
            i = x.bit_length()-1
            if i in base:
                x ^= base[i]
            else:
                base[i] = x
                break
    return base


def contains(base,x):
    while x:
        i = x.bit_length()-1
        if i not in base:
            return False
        x ^= base[i]
    return True


def tensor(factors):
    v = 1
    step = 1
    for fac in factors:
        v = (v if fac&1 else 0) ^ ((v<<step) if fac&2 else 0)
        step *= 2
    return v


def ideal_span(n,local,groups):
    """One annihilator per listed group, arbitrary factors on all other sites."""
    def visit(k,positions,partial):
        if k == len(groups):
            pool = [partial.get(i,(1,2)) for i in range(n)]
            for fac in product(*pool):
                yield tensor(fac)
            return
        group = groups[k]
        for i in positions:
            if local[group][i]:
                yield from visit(k+1,positions-{i},{**partial,i:local[group][i]})
    return list(pivots(visit(0,set(range(n)),{})).values())


def test_ideals():
    rng = Random(61993)
    tests = 0
    for n,q,d in ((4,2,0),(5,3,0),(5,2,1)):
        s = q*(d+1)
        for _ in range(32):
            local = []
            for a in range(q):
                ranks = [1]*n
                if rng.randrange(2):
                    ranks[:2] = [0,2]
                    rng.shuffle(ranks)
                local.append([() if k==0 else (1,2) if k==2 else (rng.choice((1,2,3)),)
                              for k in ranks])
            components = [ideal_span(n,local,[a]*s) for a in range(q)]
            perpendicular = [v for V in components for v in orthogonal_basis(V,1<<n)]
            intersection = orthogonal_basis(perpendicular,1<<n)
            P = pivots(ideal_span(n,local,[a for a in range(q) for _ in range(d+1)]))
            assert all(contains(P,x) for x in intersection)
            tests += 1
    return tests


def wedge(vectors,dim,degree):
    coeff = {0}
    for v in vectors:
        nxt = set()
        for term in coeff:
            for i in range(dim):
                b = 1<<i
                if not term&b and v&b:
                    nxt.symmetric_difference_update([term|b])
        coeff = nxt
    inds = [sum(1<<i for i in s) for s in combinations(range(dim),degree)]
    return sum(1<<i for i,c in enumerate(inds) if c in coeff)


def test_torus():
    # For each three-plane, the lowest-weight exterior monomials form exactly
    # the Pluecker vector of a site-split three-plane. Test both weights and
    # recovered local dimensions on ALL three-planes in six dimensions.
    n = 3
    inds = list(combinations(range(2*n),n))
    weights = [sum(i//2+1 for i in s) for s in inds]
    planes = list(subspaces(2*n,n))
    split_masks = set()
    for local in product(((),(1,),(2,),(3,),(1,2)),repeat=n):
        if sum(map(len,local))==n:
            vectors = [v<<(2*i) for i,desc in enumerate(local) for v in desc]
            split_masks.add(wedge(vectors,2*n,n))
    for base in planes:
        f = wedge(base,2*n,n)
        best = min(w for i,w in enumerate(weights) if f>>i&1)
        init = sum(1<<i for i,w in enumerate(weights) if w==best and f>>i&1)
        assert init in split_masks
    return len(planes)


def test_width():
    rng = Random(22813)
    n = 8
    count = 0
    for _ in range(240):
        def random_formula():
            answer = []
            for _ in range(rng.randrange(1, 7)):
                sites = rng.sample(range(n), rng.randrange(1, 4))
                mask = sum(1<<i for i in sites)
                answer.append((mask,rng.randrange(1<<n)&mask))
            return answer
        family = [random_formula() for _ in range(2)]
        pinned = value = 0
        for cnf in family:
            live = [(m,b) for m,b in cnf if not ((b^value)&m&pinned)]
            if not live:
                continue
            m,b = live[0]
            pinned |= m
            value = (value&~m)|b
        assert pinned.bit_count() <= 6
        answers = {tuple(all((x&m)!=b for m,b in cnf) for cnf in family)
                   for x in range(1<<n) if (x&pinned)==value}
        assert len(answers)==1
        count += 1
    return count


if __name__ == "__main__":
    print("Ideal intersections versus products in physical multidegree:", test_ideals())
    print("Torus initial Pluecker vectors over all binary three-planes:", test_torus())
    print("Common constant subcubes of bounded-width CNFs:",test_width())
