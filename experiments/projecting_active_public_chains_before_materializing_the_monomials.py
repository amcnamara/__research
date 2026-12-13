"""Public matching constraints to parity projections of arbitrary binary chains.

Each evaluation is over a group ring in characteristic two. Double the
cyclic orders before the symmetric determinant so doubling loses no labels.
The sign of each edge literal uses one-based positive variable numbers.
"""

from collections import defaultdict
from functools import lru_cache, reduce
from operator import xor


def parse(clauses):
    """Recognize exact-one triples and at most logarithmically many XOR triples."""
    scopes = defaultdict(set)
    for clause in clauses:
        scope = tuple(sorted(map(abs, clause)))
        if len(set(scope)) != 3 or len(scope) != 3 or scope[0] < 1:
            raise ValueError("proper triple required")
        bad = sum(1 << i for i,e in enumerate(scope) if -e in clause)
        scopes[scope].add(bad)
    vertex, tags, target = [], [], []
    for scope, bad in sorted(scopes.items()):
        if bad == {0,3,5,6,7}:
            vertex.append(scope)
        elif bad in ({1,2,4,7}, {0,3,5,6}):
            tags.append(scope)
            target.append(int(0 in bad))
        else:
            raise ValueError("unrecognized record")
    occur = defaultdict(list)
    for i, group in enumerate(vertex):
        for e in group:
            occur[e].append(i)
    m = len(occur)
    if (not m or set(occur) != set(range(1,m+1)) or
        any(len(h) != 2 for h in occur.values()) or
        len({tuple(h) for h in occur.values()}) != m or
        any(e not in occur for row in tags for e in row) or 2**len(tags) > m):
        raise ValueError("outside the cubic template or the label budget")
    edges = [(u,v,tuple(int(e in row) for row in tags))
             for e,(u,v) in sorted(occur.items())]
    return len(vertex), edges, tuple(target)


def group_det(a, mod):
    """Determinant via the division-free recursion on trailing principal blocks."""
    one = frozenset([tuple(0 for _ in mod)])
    zero = frozenset()

    def times(p,q):
        ans = set()
        for x in p:
            for y in q:
                z = tuple((i+j) % m for i,j,m in zip(x,y,mod,strict=True))
                if z in ans:
                    ans.remove(z)
                else:
                    ans.add(z)
        return frozenset(ans)

    def dot(p,q):
        return reduce(xor, (times(x,y) for x,y in zip(p,q,strict=True)), zero)

    # At each step attach one new row and column to the existing suffix.
    coeff = [one]
    for k in reversed(range(len(a))):
        row = a[k][k+1:]
        v = [r[k] for r in a[k+1:]]
        series = [one,a[k][k]]
        for _ in range(len(v)):
            series.append(dot(row,v))
            v = [dot(r[k+1:],v) for r in a[k+1:]]
        coeff = [dot(coeff[:i+1],series[i::-1][:len(coeff)]) for i in range(len(series))]
    return coeff[-1]


def parity(n, edges, orders, doubled=True):
    """Return the label sums occurring on an odd number of perfect matchings."""
    if n % 2:
        return set()
    assert all(z > 0 for z in orders)
    matrix = [[frozenset() for _ in range(n)] for _ in range(n)]
    for u,v,t in edges:
        assert len(t) == len(orders) and all(0 <= x < z for x,z in zip(t,orders))
        assert u != v and not matrix[u][v]
        matrix[u][v] = matrix[v][u] = frozenset([t])
    raw = group_det(matrix, [2*z if doubled else z for z in orders])
    if not doubled:
        return raw
    assert all(not any(x & 1 for x in t) for t in raw)
    return {tuple(x//2 for x in t) for t in raw}


class Projection:
    """Fix one public weight vector for all queries of a trial."""

    def __init__(self, clauses, weights):
        self.n, edges, target = parse(clauses)
        self.m = len(edges)
        self.bound = 1 << (2*self.m-1).bit_length()
        if len(weights) != self.m or any(not 1 <= x <= self.bound for x in weights):
            raise ValueError("invalid assignment of isolating weights")
        self.edges = [(u,v,t+(x,)) for (u,v,t),x in zip(edges,weights)]
        self.orders = (2,)*len(target)+(self.m*self.bound+1,)
        available = parity(self.n, self.edges, self.orders)
        low = min((t[-1] for t in available if t[:-1] == target), default=None)
        self.cell = None if low is None else target+(low,)

    @lru_cache(maxsize=4096)
    def affine_product(self, tests):
        """Return the XOR of a product of affine bits over the selected cost cell."""
        if self.cell is None or len(tests) > 20:
            raise ValueError("empty cell or too many tests")
        if any(not 0 <= f < 2 << self.m for f in tests):
            raise ValueError("tag")
        tagged = [(u,v,t+tuple((f >> i)&1 for f in tests))
                  for i,(u,v,t) in enumerate(self.edges,1)]
        sums = parity(self.n,tagged,self.orders+(2,)*len(tests))
        return int(self.cell+tuple(1 ^ (f&1) for f in tests) in sums)

    def direct(self):
        return sum(self.affine_product((1 << (j+1),)) << j for j in range(self.m))

    def chain(self, f, powers, origin, slope, xi, h, slots):
        """Powers assign exponents to constant one, then to edges in order."""
        if (len(powers) != self.m+1 or min(powers) < 0 or max(powers) >= f.q or
                len(origin) % 2 != 1 or len(origin) > 39):
            raise ValueError("encoding shape")
        total = 0
        for point, factor in zip(f.sample(origin,slope,slots),f.powers(xi,slots),strict=True):
            forms = []
            for j in range(0, len(point), 2):
                z = point[j]
                last = j == len(point)-1
                mask = h if last else point[j+1]
                coefficients = list(f.powers(z,max(powers)+1))
                form = 0
                for i,e in enumerate(powers):
                    value = f.mul(coefficients[e],factor) if last else coefficients[e]
                    form |= ((mask & value).bit_count() % 2) << i
                forms.append(form)
            total ^= self.affine_product(tuple(forms))
        return total


def valid(clauses, x):
    return all(any(((x >> (abs(a)-1))&1) == int(a > 0) for a in c) for c in clauses)


def draw(clauses, randbits):
    """Bounded binary randomness on both signs. No resampling loop."""
    m = len(parse(clauses)[1])
    return Projection(clauses, [1+randbits((2*m-1).bit_length()) for _ in range(m)])


def direct_trial(clauses, randbits):
    p = draw(clauses,randbits)
    if p.cell is not None:
        x = p.direct()
        if valid(clauses,x):
            return x
    return None
