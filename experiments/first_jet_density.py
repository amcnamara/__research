"""Exact small checks for first-jet cap and dual-number flag identities."""
from itertools import product
from random import Random
from semantic_subcube_lifting import subspaces


def dot(a,b):
    return (a & b).bit_count() % 2


def bilinear(a,b):
    return dot(a,(b ^ ((b & 2) >> 1)))


def cap_test():
    counts = 0
    for l in (1,2,3):
        for v in (1,2,3):
            if l == v:
                continue
            f = [bilinear(l,l), bilinear(l,v) ^ bilinear(v,l), bilinear(v,v)]
            assert f[0] == f[1] == 1
            current = [1]
            for step in range(1,9):
                new = [0] * (len(current)+2)
                for i, x in enumerate(current):
                    for j,y in enumerate(f):
                        new[i+j] ^= x*y
                current = new
                if step in (2,4,8):
                    assert current[0] == 1 and not any(current[1:step])
                    counts += 1
    return counts


def rank(cols):
    basis = {}
    for x in cols:
        while x:
            j = x.bit_length()-1
            if j in basis:
                x ^= basis[j]
            else:
                basis[j] = x
                break
    return len(basis)


def combine(cols,x):
    answer = 0
    for i,c in enumerate(cols):
        if (x >> i) & 1:
            answer ^= c
    return answer


def cofactors(cols):
    n = len(cols)
    return sum((rank(cols[:i]+cols[i+1:]) == n-1) << i for i in range(n))


def rectangular():
    n = 3
    count = 0
    for cols in product(range(4),repeat=6):
        a,b = list(cols[:n]), list(cols[n:])
        for active in (0,3,5,7):
            bs = [x if (active >> i) & 1 else 0 for i,x in enumerate(b)]
            u = cofactors(a)
            v = 0
            for i in range(n):
                cs = a.copy()
                cs[i] = bs[i]
                # Its i-th cofactor does not depend on the replacement and must be deleted.
                v ^= cofactors(cs) & ~(1 << i)
            k = [w for w in range(1 << n) if not combine(a,w)]
            lifts = [w for w in k if any(combine(a,z) == combine(bs,w) for z in range(1 << n))]
            assert combine(a,v) == combine(bs,u)
            proxy = len(k) == 2 or (len(k) == 4 and len(lifts) == 2)
            for gamma in (0,1):
                nonzero = bool((u & active) or (v ^ (u*gamma)))
                if len(k) != 2 or u & active:
                    assert proxy == nonzero
            count += 1
    return count


def relation_cost():
    rng = Random(74403)
    count = 0
    for dims in ((2,1),(2,2),(2,1,2),(3,2),(1,1,2,1)):
        n = sum(dims)
        spaces = list(subspaces(n))
        for _ in range(480):
            v = rng.choice(spaces)
            labels = [rng.choice((1,2,3)) for _ in dims]
            mu = [rng.choice([e for e in range(4) if e != l]) for l in labels]
            projected = {1:0,2:0,3:0}
            for j,(d,l) in enumerate(zip(dims,labels)):
                projected[l] |= ((1 << d)-1) << sum(dims[:j])
            parts = []
            for x in v:
                z1 = z2 = 0
                for j,(d,l,e) in enumerate(zip(dims,labels,mu)):
                    p = sum(dims[:j])
                    val = (x >> p) & ((1 << d)-1)
                    nz = ((val >> 1) & 1) if d >= 2 else 0
                    z1 |= (((val if l & 1 else 0) ^ (nz if e & 1 else 0)) << p)
                    z2 |= (((val if l & 2 else 0) ^ (nz if e & 2 else 0)) << p)
                parts.extend((z1,z2))
            cost = rank(parts)
            assert 1 << cost >= len(v)
            if 1 << cost == len(v):
                assert all((x & mask) in v for mask in projected.values() for x in v)
            count += 1
    return count


if __name__ == '__main__':
    print(f'{cap_test()} type caps, {rectangular()} exact rectangular cofactor cases, '
          f'{relation_cost()} nilpotent relation-cost examples passed')


def xor_sets(items):
    total = set()
    for item in items:
        total ^= item
    return total


def wedge(f,g):
    total = set()
    for x in f:
        for y in g:
            if not x & y:
                total ^= {x | y}
    return total


def vol(vectors):
    f = {0}
    for v in vectors:
        f = wedge(f,{1 << i for i in range(v.bit_length()) if (v >> i) & 1})
    return f


def contract(f,rows):
    for row in rows:
        nxt = set()
        for x in f:
            live = x & row
            while live:
                bit = live & -live
                live ^= bit
                nxt ^= {x ^ bit}
        f = nxt
    return f


def independent_basis(xs):
    basis = []
    for x in xs:
        if rank(basis+[x]) != len(basis):
            basis.append(x)
    return basis


def orientations():
    rng = Random(861)
    masks_checked = ambiguities = valid = 0
    for _ in range(700):
        s = rng.choice((1,2))
        m = rng.randrange(s+2,s+5)
        k = s+1
        classes = [0] * m
        for i in range(1,m):
            classes[i] = rng.randrange(2)
        types = [sum(1 << i for i,c in enumerate(classes) if c == j) for j in set(classes)]
        top = [rng.randrange(1 << (2*m)) for i in range(m-k)]
        bottom = [rng.randrange(1 << (2*m)) | (1 << (2*m+i)) for i in range(2*s)]
        def apply(rows,w):
            return sum(dot(rr,w) << i for i,rr in enumerate(rows))
        ker = [x for x in range(1 << m) if not apply(top,x)]
        K = independent_basis(ker)
        j = len(K) - k
        physical = [1 << i for i in range(m)]
        p0 = vol(K) if not j else set()
        assert p0 == contract(vol(physical),top)
        cores = []
        for i in range(1+len(types)):
            cores.append({x << (2*m) for x in range(1 << (2*s)) if x.bit_count() == s and rng.randrange(2)})
        actual = surrogate = wedge(p0,cores[0])
        accurate = all(all((x & t) != 0 for x in ker if x) for t in types) if not j else True
        for t,core in zip(types,cores[1:]):
            true = xor_sets(contract(vol(physical[:i]+[1 << (m+i)]+physical[i+1:]),top)
                            for i in range(m) if (t >> i) & 1)
            lifts = {u: [v for v in range(1 << m) if apply(top,v) == apply(top,(u&t) << m)] for u in ker}
            pred = set()
            if not j:
                for i,u in enumerate(K):
                    v = rng.choice(lifts[u])
                    pred ^= vol(K[:i]+[v | ((u & t) << m)]+K[i+1:])
                assert true ^ pred in (set(),p0)
                ambiguities += true != pred
            elif j == 1:
                lift_space = independent_basis([u for u in ker if lifts[u]])
                if len(lift_space) == k:
                    pred = vol(lift_space)
                assert true == pred
            else:
                assert not true
            z = sum(contract(wedge(p0,core),bottom))
            trial = sum(contract(wedge(pred,core),bottom))
            assert ((trial >> m) & ((1 << m)-1)) == z & t
            actual = actual ^ wedge(true,core)
            surrogate = surrogate ^ wedge(pred,core)
            masks_checked += 1
        if accurate:
            assert bool(contract(actual,bottom)) == bool(contract(surrogate,bottom))
            valid += 1
    assert ambiguities and valid
    return masks_checked,ambiguities,valid


if __name__ == '__main__':
    masks,unfixed,good = orientations()
    print(f'{masks} block-derivative identities, {unfixed} genuine orientation offsets and '
          f'{good} good full cluster zero-tests passed')


def span_insert(space, row):
    return space | {x ^ row for x in space}


def state_moment():
    # Two arbitrary R-generators over two sites, one common bottom row, separate top rows.
    # Compare a weighted injection moment directly and by local span/paired-bit states.
    m = 2
    labels = ((1,2),(3,1))
    complements = ((2,1),(1,2))
    def y_rows(i,x):
        out = [0,0]
        for c in range(2):
            block = (x >> (2*c)) & 3
            for bit in range(2):
                l = (labels[c][i] >> bit) & 1
                e = (complements[c][i] >> bit) & 1
                out[bit] |= ((block*l ^ ((block & 1) << 1)*e) << (2*c))
        return out
    def accepted(xrows, paired):
        # A fixed test of socle injections and one mixed bottom pairing.
        return any(x & 1 for x in xrows) and any(x & 4 for x in xrows) and dot(paired,10)
    states = {(frozenset({0}),frozenset({0}),0):1}
    for i in range(m):
        nxt = {}
        for (xs,ys,p),count in states.items():
            for x in range(16):
                a,b = y_rows(i,x)
                xx = frozenset(span_insert(xs,x))
                yy = frozenset(span_insert(span_insert(ys,a),b))
                for j in range(4):
                    key = xx, yy, p ^ (a*(j&1)) ^ (b*(j>>1))
                    nxt[key] = nxt.get(key,0) + count
        states = nxt
    dynamic = 0
    for (xs,ys,p),count in states.items():
        if accepted(xs,p):
            r = sum(rank([(y >> (2*c)) & 3 for y in ys]) for c in range(2))
            dynamic += count << (4*m-r)
    direct = 0
    for xs in product(range(16),repeat=m):
        rows = [z for i in range(m) for z in y_rows(i,xs[i])]
        def row_eval(h):
            return combine(rows,h)
        successes = sum(accepted(xs,row_eval(j)) for j in range(1 << (2*m)))
        allowed0 = sum(not row_eval(h) & 3 for h in range(1 << (2*m)))
        allowed1 = sum(not row_eval(h) & 12 for h in range(1 << (2*m)))
        direct += successes * allowed0 * allowed1
    assert dynamic == direct and direct
    return len(states),direct


if __name__ == '__main__':
    states,weight = state_moment()
    print(f'{states} dynamic flag states reproduce direct weighted count {weight}')
