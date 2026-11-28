"""Finite controls for recovering signed planted words from the pair energy."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import acos, pi, sqrt
from statistics import NormalDist


def pair_weights(row):
    for (i, s), (j, t) in combinations(row, 2):
        yield tuple(sorted((i, j))), s*t


def planted_row(w, scope, minority):
    return [(i, w[i] * (-1 if k == minority else 1)) for k, i in enumerate(scope)]


def score(rows, word):
    return sum(len({s*word[i] for i,s in row}) == 1 for row in rows)


def triangle_check():
    count = 0
    for first in range(21):
        for second in range(21-first):
            probs = [Q(first,20),Q(second,20),Q(20-first-second,20)]
            # The weight opposite each vertex is indexed by that vertex.
            a,b,c = [1-2*p for p in probs]
            lap = [[b+c,-c,-b],[-c,a+c,-a],[-b,-a,a+b]]
            principal = [lap[i][i]*lap[j][j]-lap[i][j]**2 for i,j in combinations(range(3),2)]
            assert sum(lap[i][i] for i in range(3)) == 2
            assert principal == [1-2*sum(p*p for p in probs)]*3
            count += 1
    return count


def adaptive_control():
    w = (1,-1,-1,1,1)
    count = 0
    def descend(prefix, mass, centered):
        nonlocal count
        if len(prefix) == 3:
            return [mass*v for v in centered]
        shift = sum((j+1)*x for j,x in enumerate(prefix)) % len(w)
        scope = tuple((shift+k) % len(w) for k in (0,1,3))
        p = [Q(1,5)]*3
        p[shift%3] = Q(3,5)
        aggregate = [Q(0)]*len(centered)
        for minority in range(3):
            actual = planted_row(w,scope,minority)
            inc = []
            for word in product((-1,1), repeat=len(w)):
                raw = sum(s*word[i]*word[j] for (i,j),s in pair_weights(actual))
                mean = sum(-(1-2*p[k])*w[scope[i]]*w[scope[j]]*word[scope[i]]*word[scope[j]]
                           for k in range(3) for i,j in [tuple(l for l in range(3) if l != k)])
                inc.append(raw-mean)
            result = descend(prefix+(minority,),mass*p[minority],
                             [a+b for a,b in zip(centered,inc)])
            aggregate = [a+b for a,b in zip(aggregate,result)]
        assert aggregate == [mass*v for v in centered]
        count += len(centered)
        return aggregate
    descend((),Q(1),[Q(0)]*32)
    return count


def signed_coefficients(rows):
    coeff = Counter()
    for row in rows:
        for edge, s in pair_weights(row):
            coeff[edge] += s
    return coeff


def positive_definite(matrix):
    # Exact LDL Schur complements on a positive definite principal minor.
    a = [[Q(x) for x in row] for row in matrix]
    while a:
        if a[0][0] <= 0:
            return False
        a = [[a[i][j]-a[i][0]*a[0][j]/a[0][0] for j in range(1,len(a))]
             for i in range(1,len(a))]
    return True


def exact_certified_gram(coeff, n):
    # Finite oracle: enumerate Boolean candidates, then certify the attained
    # vector optimum by an exact PSD dual. Only final pair coefficients enter.
    for word in product((-1,1), repeat=n):
        dual = [[0]*n for _ in range(n)]
        for (i,j),value in coeff.items():
            theta = -value*word[i]*word[j]
            dual[i][i] += theta
            dual[j][j] += theta
            dual[i][j] -= theta
            dual[j][i] -= theta
        if positive_definite([row[:-1] for row in dual[:-1]]):
            return word
    raise AssertionError("fixture has no strictly certified word")


def exact_control():
    w = (1,-1,-1,1,-1)
    rows = [planted_row(w, scope, minority) for scope in combinations(range(5),3)
            for minority in (0,0,0,1,2)]
    coeff = signed_coefficients(rows)
    word = exact_certified_gram(coeff,5)
    assert score(rows,word) == 0
    assert any(value*word[i]*word[j] > 0 for (i,j),value in coeff.items())
    # These five-row tables exactly match the conditional expectation.
    for z in product((-1,1), repeat=5):
        scaled = sum(value*z[i]*z[j] for (i,j),value in coeff.items())
        assert scaled == 4*score(rows,z)-len(rows)
    # One adversarial scope/sign replacement. Its contribution changes by
    # at most four on signs, and by at most 9/2 on arbitrary unit Grams.
    noisy = rows[1:] + [[(1,1),(2,1),(4,1)]]
    assert score(noisy, word) <= 1
    return rows


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def sign(x):
    return 1 if x >= 0 else -1


def rounded_control(rows):
    v = [(1,.5,-.5),(-.2,1.5,-1),(-1.,.3,-.8),(.9,-.5,.7),(-.4,-.7,.25)]
    coeff = signed_coefficients(rows)
    m = len(rows)
    gaussian = NormalDist()
    grid = [round(gaussian.inv_cdf((j+.5)/31),6) for j in range(31)]
    def pair_mean(a,b,i,j,cut):
        va,vb = v[i][cut:],v[j][cut:]
        u = sqrt(dot(va,va))
        if not u:
            s = sqrt(dot(vb,vb))
            return sign(a)*sum(sign(b+s*y) for y in grid)/len(grid)
        cov = dot(va,vb)/u
        var = max(0., dot(vb,vb)-cov*cov)
        if var < 1e-14:
            return sum(sign(a+u*x)*sign(b+cov*x) for x in grid)/len(grid)
        return sum(sign(a+u*x)*sign(b+cov*x+sqrt(var)*y) for x in grid for y in grid)/len(grid)**2
    def evaluate(prefix):
        bias = [dot(prefix,z) for z in v]
        terms = [val*pair_mean(bias[i],bias[j],i,j,len(prefix)) for (i,j),val in coeff.items()]
        return (1+sum(terms)/m)/4
    initial = (1+sum(val*(1-2*acos(dot(v[i],v[j])/sqrt(dot(v[i],v[i])*dot(v[j],v[j])))/pi)
                     for (i,j),val in coeff.items())/m)/4
    prefix = []
    for _ in range(3):
        prefix.append(min(grid,key=lambda t:evaluate(prefix+[t])))
    actual = score(rows, [sign(dot(prefix,z)) for z in v])/m
    assert abs(evaluate(prefix)-actual) < 1e-12
    assert actual < initial
    return actual, initial


if __name__ == "__main__":
    print(f"{triangle_check()} exact triangle spectra; "
          f"{adaptive_control()} adaptive conditional identities")
    rows = exact_control()
    actual,initial = rounded_control(rows)
    print("50-row signed realization: certified full SDP optimum and a frustrated planted pair")
    print(f"noncollinear control: rounded loss {actual:.6f}, ideal hyperplane mean {initial:.6f}")
