"""Exact source/crossover moments and a shared rank-ten realization of a pinned planar NO."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import sqrt

from contextual_plane_relaxation import I4, ZERO, add, mul, scale, square_contexts, trace

A = scale(8, I4)
square_sum = lambda seq: tuple(map(sum, zip(*seq)))


def odd_rows(names, values, label):
    x, y, z = names
    p, q, r = [(label, j) for j in range(3)]
    def extend(row):
        a, b, c = (row[w] for w in names)
        assert (a+b+c) % 2 == 1
        row.update({p: int(not a and not c), q: int(not a and not b), r: int(not b and not c)})
    for row in values:
        extend(row)
    return [(x, p, q), (y, q, r), (z, r, p)]


def base():
    projectors = {'one': A, 'zero': ZERO, 'y0': ZERO, 'z0': ZERO, 'guard': A}
    clauses = [('one', 'zero', 'y0'), ('one', 'zero', 'z0'), ('one', 'y0', 'z0')]
    for h, (indices, parity, _, sectors) in enumerate(square_contexts()):
        names = [f'x{i}' for i in indices]
        values = [dict(zip(names, w)) for w in product(range(2), repeat=3)
                  if sum(w) % 2 == parity]
        measures = [p for p in sectors if trace(p)]
        if h < 5:
            neg = ('not', h)
            for row in values:
                row[neg] = 1-row[names[2]]
            clauses += [(names[2], neg, 'zero')]
            clauses += odd_rows([*names[:2], neg], values, ('even', h))
        else:
            for row in values:
                row['middle'] = 1 ^ row[names[0]] ^ row[names[1]]
                row['guard'] = 1
            clauses += odd_rows([*names[:2], 'middle'], values, 'first')
            clauses += odd_rows(['middle', names[2], 'guard'], values, 'second')
        for name in values[0]:
            p = tuple(sum(p[i] * row[name] for p,row in zip(measures, values)) for i in range(16))
            assert projectors.setdefault(name, p) == p
    assert all(mul(p, p) == scale(8,p) for p in projectors.values())
    for row in clauses:
        assert len(set(row)) == 3
        a,b,c = [projectors[v] for v in row]
        assert square_sum((a,b,c)) == A and mul(a,b) == mul(b,c) == mul(a,c) == ZERO
    return projectors, clauses


def switch():
    raw = []
    for x, y in product(range(2), repeat=2):
        raw.append({'a': x, 'b': y, 'c': 1^x^y, 'd': x, 'e': y})
    clauses = []
    for names in [('a', 'b', 'c'), ('b', 'c', 'd'), ('a', 'c', 'e')]:
        clauses += odd_rows(names, raw, names)
    assert all(sum(w[x] for x in row) == 1 for row in clauses for w in raw)
    # No other extensions of any four boundary bits, by eliminating the three triangles.
    fibers = Counter()
    for a,b,c,d,e in product(range(2), repeat=5):
        if all(sum(t)%2 == 1 for t in [(a,b,c),(b,c,d),(a,c,e)]):
            fibers[a,b,d,e] += 1
    assert fibers == {(a,b,a,b): 1 for a,b in product(range(2), repeat=2)}
    return raw, clauses


def vec(p):
    # A is 8P. Normalized HS inner product is Tr(PQ)/4.
    return tuple(p[4*i+j] * (1 if i == j else sqrt(2))/16
                 for i in range(4) for j in range(i,4))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def residual(v, basis):
    return [a-sum(dot(v,b)*b[i] for b in basis) for i,a in enumerate(v)]


def unit(v):
    norm = sqrt(dot(v,v))
    return [y/norm for y in v]


@lru_cache(None)
def check_patch(x,y):
    raw, clauses = switch()
    weights = [trace(mul(x if w['a'] else add(A,scale(-1,x)),
                         y if w['b'] else add(A,scale(-1,y)))) for w in raw]
    atoms = [mul(x if w['a'] else add(A,scale(-1,x)),
                 y if w['b'] else add(A,scale(-1,y))) for w in raw]
    assert all(dot(a,b)==0 for a,b in combinations(atoms,2))
    assert [dot(a,a) for a in atoms] == [64*w for w in weights]
    assert square_sum(atoms[2:]) == scale(8,x)
    assert square_sum(atoms[1::2]) == scale(8,y)
    assert min(weights) >= 0 and sum(weights) == 256
    assert sum(w*r['a'] for w,r in zip(weights,raw)) == 8*trace(x)
    assert sum(w*r['b'] for w,r in zip(weights,raw)) == 8*trace(y)
    assert sum(w*r['a']*r['b'] for w,r in zip(weights,raw)) == trace(mul(x,y))
    f = {key: [sqrt(w/256)*word[key] for w,word in zip(weights,raw)] for key in raw[0]}
    one = [sqrt(w/256) for w in weights]
    source_basis, target_basis = [], []
    for v,t in zip((one,f['a'],f['b']), map(vec,(A,x,y))):
        l,r = residual(v,source_basis), residual(t,target_basis)
        assert abs(dot(l,l)-dot(r,r)) < 1e-10
        if dot(l,l)>1e-12:
            source_basis.append(unit(l))
            target_basis.append(unit(r))
    for i,w in enumerate(weights):
        if not w:
            continue
        l = residual([int(j==i) for j in range(4)],source_basis)
        if dot(l,l)<1e-12:
            continue
        candidates = [residual([int(j==i) for j in range(10)],target_basis) for i in range(10)]
        r = max(candidates,key=lambda v:dot(v,v))
        source_basis.append(unit(l))
        target_basis.append(unit(r))
    def embed(v):
        return [sum(dot(v,s)*t[i] for s,t in zip(source_basis,target_basis)) for i in range(10)]
    vectors = {k: embed(v) for k,v in f.items()}
    for k,p in [('a',x),('d',x),('b',y),('e',y)]:
        assert max(abs(v-w) for v,w in zip(vectors[k],vec(p)))<1e-9
    for row in clauses:
        triple = [vectors[k] for k in row]
        assert max(abs(sum(t)-w) for t,w in zip(zip(*triple),vec(A))) < 1e-9
        assert all(abs(dot(a,b))<1e-9 for a,b in combinations(triple,2))
    return mul(x,y) != mul(y,x)


def control():
    ps, rows = base()
    # Route a wire per occurrence; grouped variable fans and grouped clauses occupy opposite ends.
    targets = [(i,j) for i,row in enumerate(rows) for j in range(len(row))]
    wire = lambda w: rows[w[0]][w[1]]
    order = sorted(targets,key=lambda w:repr(wire(w)))
    crossings = noncommuting = 0
    for end, w in enumerate(targets):
        at = order.index(w)
        while at>end:
            a,b = order[at-1],order[at]
            noncommuting += check_patch(ps[wire(a)],ps[wire(b)])
            order[at-1],order[at] = b,a
            crossings += 1
            at -= 1
    counts = [0,0]
    for values in product(range(2),repeat=9):
        parity = [sum(values[3*i:3*i+3])%2 for i in range(3)]
        parity += [sum(values[i::3])%2 for i in range(3)]
        if not any(parity[:5]):
            counts[parity[5]] += 1
    assert counts == [16,0] and noncommuting>0
    return len(rows),crossings,noncommuting,len(rows)+9*crossings,counts


def rounding_check():
    # Four equiprobable classical atoms; the first two share an anchor direction.
    groups = [(0, 1), (2,), (3,)]
    total, ties = 0, 0
    for partition in product(range(3), repeat=4):
        loss = leakage = F(0)
        for group in groups:
            p = F(len(group), 4)
            local = [F(sum(partition[i]==j for i in group), len(group)) for j in range(3)]
            loss += p*int(max(local) <= F(1,2))
            leakage += p*sum(x*(1-x) for x in local)
        assert loss <= 2*leakage
        ties += int(loss > 0)
        total += 1
    return total, ties


if __name__ == "__main__":
    print("source triples, planar swaps, noncommuting swaps, planar triples, Boolean guard counts",
          *control())
    print("rank-four coordinate-rounding row partitions and positive tie losses", *rounding_check())
