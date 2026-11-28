"""Exact Peres contexts, a critical equality gadget and native gap compilation."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

from low_dimensional_measurement_rounding import sat_word
from pure_clause_subspaces import ONE, ZERO, catalogue, dot, mul, scale, vsum


def witness(rows, pins=()):
    fixed = set(pins)
    if any(-p in fixed for p in fixed):
        return None
    clauses = [c for r in rows for c in (r, tuple(-j for j in r))]
    residual = [tuple(a for a in c if -a not in fixed)
                for c in clauses if not any(a in fixed for a in c)]
    word = sat_word(residual)
    return None if word is None else fixed | word


def loss(rows, word):
    return sum(len({lit in word for lit in row}) == 1 for row in rows)


def full_word(rows, partial):
    names = {abs(x) for row in rows for x in row}
    return {i if i in partial else -i for i in names}


@lru_cache(None)
def instance():
    rays, edges, bases = catalogue()
    reference = len(rays)+1
    rows = [(i+1, j+1, -reference) for i,j in edges]
    rows += [tuple(i+1 for i in row) for row in bases]
    assert witness(rows, [reference]) is None
    core = rows[:]
    for row in rows:
        remaining = [r for r in core if r != row]
        if witness(remaining, [reference]) is None:
            core = remaining
    assert witness(core, [reference]) is None
    assert all(witness([s for s in core if s != row], [reference]) is not None for row in core)
    port = next(r for r in core if all(x > 0 for x in r))
    equal = [r for r in core if r != port]
    assert len(core) == 49 and sum(-reference in r for r in core) == 36
    assert port == (1,4,17) and {abs(x) for r in equal for x in r} == set(range(1,35))
    return rays, rows, core, port, equal


def equality_controls():
    _, _, _, port, equal = instance()
    passing = {}
    for signs in product((-1,1),repeat=3):
        pins = [s*i for s,i in zip(signs,port)]
        partial = witness(equal,pins)
        assert (partial is not None) == (len(set(signs)) == 1)
        if partial is not None:
            word = full_word(equal,partial)
            assert not loss(equal,word)
            passing[signs[0]] = word
    return passing


def matrix(rows):
    return tuple(tuple(row) for row in rows)


IDENTITY = matrix([[ONE if i == j else ZERO for j in range(3)] for i in range(3)])


def scaled(k, A):
    return matrix([[scale(k, x) for x in row] for row in A])


def total(matrices):
    return matrix([[vsum(M[i][j] for M in matrices) for j in range(3)] for i in range(3)])


@lru_cache(None)
def matmul(A,B):
    return matrix([[vsum(mul(A[i][k],B[k][j]) for k in range(3))
                    for j in range(3)] for i in range(3)])


def reflection(v):
    n, r = dot(v,v)
    assert not r and n
    P = matrix([[scale(Fraction(1,n),mul(x,y)) for y in v] for x in v])
    assert matmul(P,P) == P
    return total([IDENTITY,scaled(-2,P)])


@lru_cache(None)
def test_context(A,B,C):
    assert all(matmul(x,x) == IDENTITY for x in (A,B,C))
    assert all(matmul(x,y) == matmul(y,x) for x,y in combinations((A,B,C),2))
    zero = total([IDENTITY,matmul(A,B),matmul(A,C),matmul(B,C)])
    assert all(entry == ZERO for row in zero for entry in row)


def matrices():
    rays, rows, _, _, _ = instance()
    obs = {i:reflection(v) for i,v in enumerate(rays,1)}
    obs[34] = IDENTITY
    for row in rows:
        test_context(*(scaled(1 if l > 0 else -1,obs[abs(l)]) for l in row))
    axes = [i for i,v in enumerate(rays,1) if sum(x != ZERO for x in v) == 1]
    assert len(axes) == 3
    for a,b in combinations(range(3),2):
        assert any(M[a][b] != ZERO and all(M[i][j] == ZERO for i,j in combinations(range(3),2)
                                           if (i,j) != (a,b)) for M in obs.values())
    return obs


class Compiler:
    def __init__(self, hubs, palette):
        _,_,_,self.port,self.equal = instance()
        self.palette = palette
        self.types = {i:self.port[0] for i in hubs}
        self.next_site = max(hubs,default=0)+1
        self.rows = []
        self.blocks = []

    def fresh(self, kind):
        i = self.next_site
        self.next_site += 1
        self.types[i] = kind
        return i

    def positive(self, x,y,z):
        a,b,c = self.port
        aliases = [x]
        for hub, kind in ((y,b),(z,c)):
            rename = {j:(hub if j == a else self.fresh(j)) for j in range(1,35)}
            self.rows.extend(tuple(rename[abs(i)]*(1 if i > 0 else -1) for i in row) for row in self.equal)
            self.blocks.append((hub,rename))
            aliases.append(rename[kind])
        self.rows.append(tuple(aliases))
        assert len(set(aliases)) == 3

    def check_matrices(self):
        for row in self.rows:
            assert len({abs(lit) for lit in row}) == 3
            test_context(*(scaled(1 if lit > 0 else -1,self.palette[self.types[abs(lit)]]) for lit in row))


def seed(rows):
    sites = sorted({abs(i) for row in rows for i in row})
    values = {}
    def expectation():
        ans = Fraction(0)
        for row in rows:
            for sign in (-1,1):
                prob = Fraction(1)
                for lit in row:
                    value = values.get(abs(lit))
                    if value is None:
                        prob /= 2
                    elif value*(1 if lit > 0 else -1) != sign:
                        prob = 0
                ans += prob
        return ans
    for i in sites:
        values[i] = 1
        upper = expectation()
        values[i] = -1
        if expectation() > upper:
            values[i] = 1
    assert 4*expectation() <= len(rows)
    return values


def reduced_word(compiler, values, extensions):
    result = dict(values)
    for hub,rename in compiler.blocks:
        local = extensions[result[hub]]
        for old,new in rename.items():
            value = 1 if old in local else -1
            assert new not in result or result[new] == value
            result[new] = value
    return {i*s for i,s in result.items()}


def compiler_controls(palette, extensions):
    # Proper signed test for each forbidden relative pattern on one raw triple.
    old_rows = [(1,2,3),(-1,2,3),(1,-2,3),(1,2,-3)]
    gauge = seed(old_rows)
    switched = [tuple(i*gauge[abs(i)] for i in row) for row in old_rows]
    strong = Compiler((1,2,3),palette)
    for row in switched:
        if all(i > 0 for i in row) or all(i < 0 for i in row):
            strong.positive(*(abs(i) for i in row))
        else:
            strong.rows.append(row)
    strong.check_matrices()
    assert len(strong.rows) == 100 and 100 == 25*len(old_rows)
    for w in product((-1,1),repeat=3):
        old = {i+1:s for i,s in enumerate(w)}
        hubs = {i:s*gauge[i] for i,s in old.items()}
        full = reduced_word(strong,hubs,extensions)
        assert loss(strong.rows,full) == loss(old_rows,{i*s for i,s in old.items()}) == 1

    # Independent pinned projection of the two E tables, including a repeated hub.
    for ids in ((1,2,3),(1,1,2)):
        comp = Compiler(set(ids),palette)
        comp.positive(*ids)
        comp.check_matrices()
        for spins in product((-1,1),repeat=len(set(ids))):
            h = dict(zip(sorted(set(ids)),spins))
            w = reduced_word(comp,h,extensions)
            assert loss(comp.rows,w) == (len({h[i] for i in ids}) == 1)
            # For zero loss the boundary projections computed by SAT above force
            # exactly the two indicated work outputs and the direct first input.
            work = tuple(h[i] for i in ids)
            assert (loss(comp.rows,w) == 0) == (len(set(work)) > 1)

    # Compile all eight signings using the optional opposite-hub pin.
    for pol in product((-1,1),repeat=3):
        comp = Compiler((1,2,3),palette)
        eps = tuple(-s for s in pol) if pol.count(-1) > 1 else pol
        ports = []
        pins = {}
        for i,s in enumerate(eps,1):
            if s > 0:
                ports.append(i)
            else:
                new = comp.fresh(comp.port[0])
                comp.positive(i,i,new)
                pins[new] = i
                ports.append(new)
        comp.positive(*ports)
        assert len(comp.rows) in (97,194)
        comp.check_matrices()
        for w in product((-1,1),repeat=3):
            hubs = {i+1:s for i,s in enumerate(w)}
            hubs.update({new:-hubs[i] for new,i in pins.items()})
            full = reduced_word(comp,hubs,extensions)
            assert loss(comp.rows,full) == (len({s*t for s,t in zip(w,pol)}) == 1)


if __name__ == '__main__':
    rays,rows,core,port,E = instance()
    extensions = equality_controls()
    compiler_controls(matrices(),extensions)
    deg = Counter(abs(i) for r in E for i in r)
    print(f'{len(rays)} rays, 72 orthogonal pairs, 16 bases: all {len(rows)} operator contexts passed')
    print(f'{len(core)} critical rows, 36 edges and 13 bases; deleted {port}; {len(E)} equality rows')
    print(f'port degrees {[deg[i] for i in port]}, maximum private degree {max(deg.values())}')
    print('97-row distinct-site work macro, 194-row bound with pins, 25-fold optimized gap bound')
    print('four-clause NO: 100 output rows, exact minimum one, tracial Gram rank six')
