"""A simultaneous test of masked quadratic responses and their failure.

Two independent request letters select one of two uniform binary axes.
Enumerate all real quadratic phases supported on an affine subspace of
the four-bit mask. Then correlate linear and nonlinear coefficients on
the actual signed unary layout. Neither simulation receives an address.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from a_quadratic_sign_on_a_genuine_power_address import (
    Alphabet, X, circuit, exact, parity, relabel, rename, satisfied, sign,
)
from reading_a_free_suffix_after_the_hidden_odd_powers import B, PAD, ternary


def flats(n):
    """Full coordinate lists, including every translate and rank."""
    spaces = {frozenset([0]): ()}
    for i in range(1,1<<n):
        for space,basis in tuple(spaces.items()):
            if i not in space:
                extension = space.union(i^j for j in space)
                spaces.setdefault(extension,basis+(i,))
    for space,basis in spaces.items():
        points = [0]
        for x in basis:
            points += [u^x for u in points]
        assert set(points)==space and len(points)==len(space)
        for shift in range(1<<n):
            here = [i^shift for i in points]
            if min(here)==shift:
                yield here,len(basis)


def tables(n):
    # Global sign normalized at the first point.
    for points,d in flats(n):
        polys = list(range(d))
        terms = [1<<i for i in polys]+[(1<<i)+(1<<j) for i,j in combinations(polys,2)]
        phase = [sum(1<<j for j,v in enumerate(terms) if y&v==v)
                 for y in range(len(points))]
        for h in range(1<<len(terms)):
            f = [0]*(1<<n)
            for v,a in zip(points,phase,strict=True):
                f[v] = sign(parity(a&h))
            yield tuple(f)


def two_letters():
    pair = set(tables(2))
    seen = set()
    loss = Counter()
    gain = Counter()
    for f in tables(4):
        assert f not in seen
        seen.add(f)
        costs = []
        for j in range(2):
            norm = 0
            for choice in range(2):
                axis = 1<<(2*j+choice)
                b = [u<<(2*(1-j)) for u in range(4)]
                child = [f[v]+f[v^axis] for v in b]
                size = max(map(abs,child))
                if size:
                    orientation = next(a for a in child if a)
                    assert abs(orientation)==size
                    assert tuple(a//orientation for a in child) in pair
                norm += size
            costs.append(Fraction(norm,4))
        averages = [sum(f[x] for x in (0,a,b,a^b)) for a,b in product([1,2],[4,8])]
        if len(set(averages))>1:
            costs.append(Fraction(sum(map(abs,averages)),16))
            assert min(costs)<=Fraction(7,8)
            loss[min(costs)] += 1
        best = abs(averages[0]-averages[1]-averages[2]+averages[3])
        gain[best] += 1
    assert len(seen)==4320
    print("nonconstant means, best contraction, parity by numerator/16",
          sum(loss.values()), sorted(loss.items()), sorted(gain.items()),flush=True)


def masks():
    K = Alphabet(3)
    mul = K.mul
    q = K.q
    def tr(a):
        b = mul(a,a)
        return a^b^mul(b,b)
    counts = Counter()
    for u,p,d,r,s in product(range(2),range(2),range(q),range(q),range(q)):
        # Common polar part rxy, target p tr x, linear output d(x+u).
        # Only the coefficient of the term uy changes.
        for shared in (0,1):
            b = r if shared else s
            val = sum(sign(tr(mul(p,x)^mul(d,x^u)^mul(r,mul(x,y))^mul(b,mul(u,y))))
                      for x,y in product(range(q),repeat=2))
            counts[shared,u,p,(val>0)-(val<0)] += 1
    laws = {}
    for shared in range(2):
        laws[shared] = {}
        for u in range(2):
            laws[shared][u] = {}
            for p in range(2):
                mean = Fraction(counts[shared,u,p,1]-counts[shared,u,p,-1],q**3)
                nz = 1-Fraction(counts[shared,u,p,0],q**3)
                factor = 1 if shared or not u else q
                assert mean==sign(p*u)*Fraction(57,64*factor)
                laws[shared][u][p] = mean,nz
    print("laws",laws,flush=True)
    return laws


def physical(laws):
    f,true = circuit(400)
    n,rows = f.full()
    perm,clauses = rename(n,rows,Random(847))
    start = 9+B
    def rewire(c):
        return frozenset(perm[t] if t>0 else -perm[-t] for t in c)
    columns = {abs(perm[j]) for j in (1,2,3,*range(start,start+4))}
    tests = {frozenset(c) for c in clauses if all(abs(x) in columns for x in c)}
    pins = []
    for j in range(start,start+4):
        a, = (int(x>0) for x in (-j,j) if all(rewire(c) in tests for c in ternary((x,),PAD)))
        pins.append(a)
    words = {i:abs(perm[f.tags[i,i]]) for i in range(8)}
    masks = [sum(1<<(words[i]-1) for i in words if g>>i&1) for g in range(256)]
    vectors = [sum(1<<i for i in f.direct(f.raw(x),positions=True)) for x in X]
    assert len(set(vectors))==8
    # Now score on the verified pair, with the same conditional
    # uniform masks as the earlier single-projection calculation.
    a,b = (relabel(w,perm) for w in f.pair(true))
    assert satisfied(clauses,a,b)
    print("physical",n,len(clauses))
    for j,P in [(0,5),(2,17)]:
        # For either answer, every target uses all 128 compatible masks.
        rates = [0,0]
        for label,v in enumerate(vectors):
            for g,mask in enumerate(masks):
                forecast = (1-parity(g&v))^(label>>j&1)
                rates[forecast] += parity(mask&(a^b))
        assert sorted(rates)==[448,576]
        for shared,law in laws.items():
            mean,nz = exact(pins,P,law)
            half = sum(Fraction(c,1024)*(1+sign(i)*mean)/2
                       for i,c in enumerate(rates))
            gap = half-Fraction(1,2)
            assert gap==Fraction(57,64)**4/16/(1 if shared else 64)
            print("column, shared, scores, nonzero, difference",j,shared,rates,nz,gap)


if __name__ == "__main__":
    two_letters()
    physical(masks())
