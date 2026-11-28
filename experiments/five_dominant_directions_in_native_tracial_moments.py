"""Exact controls for trace constraints, sequential losses and the weighted PCA tail."""
from fractions import Fraction as F
from itertools import combinations, product

I = (1, 0, 0, 1)
Z = (1, 0, 0, -1)
X = (0, 1, 1, 0)
T = (F(3,5), F(4,5), F(4,5), F(-3,5))


def multiply(a, b):
    return (a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3])


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def scale(c, a):
    return tuple(c*x for x in a)


def adj(a):
    return a[0], a[2], a[1], a[3]


def tr(a):
    return F(a[0]+a[3],2)


def inner(a,b):
    return tr(multiply(adj(a),b))


def projector(a, sign):
    return scale(F(1,2),add(I,scale(sign,a)))


def level_three_control():
    operators = (Z, X, T)
    evaluated = {(): I}
    for degree in range(1,7):
        for w in product(range(3),repeat=degree):
            evaluated[w] = multiply(evaluated[w[:-1]], operators[w[-1]])
    for w,m in evaluated.items():
        assert tr(m) == tr(evaluated[w[::-1]]) == tr(evaluated[w[1:]+w[:1]])
        for j in range(len(w)-1):
            if w[j] == w[j+1]:
                assert m == evaluated[w[:j]+w[j+2:]]
    basis = [w for w in evaluated if len(w)<=3]
    for u in basis:
        for v in basis:
            assert tr(evaluated[u[::-1]+v]) == inner(evaluated[u], evaluated[v])
    controls = 0
    for row in product(operators,repeat=3):
        for signs in product((-1,1),repeat=3):
            a,b,c = [scale(s,o) for s,o in zip(signs,row)]
            weights = {}
            for s,t,u in product((-1,1),repeat=3):
                path = multiply(projector(c,u), multiply(projector(b,t),projector(a,s)))
                weights[s,t,u] = inner(path,path)
            assert sum(weights.values()) == 1 and min(weights.values())>=0
            reject = weights[1,1,1] + weights[-1,-1,-1]
            endpoint = tr(multiply(a,scale(F(1,2),add(c,multiply(b,multiply(c,b))))))
            assert reject == (1 + tr(multiply(a,b)) + tr(multiply(b,c)) + endpoint) / 4
            bracket = add(multiply(b,c), scale(-1,multiply(c,b)))
            naive = (1+tr(multiply(a,b))+tr(multiply(b,c))+tr(multiply(a,c)))/4
            assert 64*(naive-reject)**2 <= inner(bracket,bracket)
            controls += 1
    return len(evaluated), len(basis)**2, controls


def weighted_pca_control():
    # Six independent Walsh signs form orthogonal diagonal reflections, regardless
    # of the unequal site multiplicities in the native endpoint measure.
    words = list(product((-1,1),repeat=3))
    cols = []
    for i,j,k in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)):
        cols.append(tuple(a**i*b**j*c**k for a,b,c in words))
    rows = [(0,1,2),(0,3,4),(1,2,4),(0,1,5)]
    checked = 0
    for denominator in (32,256,2048,16384):
        masses = [F(denominator-3,3*denominator)]*3 + [F(3,denominator)]
        endpoint = [sum(w*row.count(i)/3 for row,w in zip(rows,masses)) for i in range(6)]
        cov = [[sum(F(x*y,8) for x,y in zip(a,b)) for b in cols] for a in cols]
        assert all(cov[i][j] == (i==j) for i in range(6) for j in range(6))
        assert sum(endpoint)==1 and min(endpoint)==endpoint[5]==F(1,denominator)
        # The weighted Gram is diagonal. Replacing the one lost direction by
        # the first gives squared error 2, exactly twice the spectral tail.
        err = sum(F((a-b)**2,8) for a,b in zip(cols[0],cols[5]))
        assert err*endpoint[5] == 2*min(endpoint)
        assert sum(w for r,w in zip(rows,masses) if 5 in r) == 3*endpoint[5]
        for row in rows:
            loss = F(sum(len({cols[i][h] for i in row})==1 for h in range(8)),8)
            assert loss == F(1+sum(cov[i][j] for i,j in combinations(row,2)),4)
            checked += 1
    return checked


def outer_substitution_control():
    probes = []
    for source in product((0,1),repeat=3):
        for switches in product((0,1),repeat=3):
            a,b,c = (bit ^ flip for bit,flip in zip(source,switches))
            private = (1-a)*(1-b)
            fails = lambda row: len(set(row)) == 1
            assert not fails((a,b,private))
            assert fails((1-private,c,0)) == (a==b==c==0)
            sites = [1-2*value for value in (*source,private,0)]
            # The substituted inner moment matrix is exactly an outer product,
            # including the degree-two private sign.
            keys = [()] + [(i,) for i in range(5)] + list(product(range(5),repeat=2))
            mon = {w: scalar_sign_product(sites,w) for w in keys}
            assert all(mon[u]*mon[v] == scalar_sign_product(sites,u[::-1]+v)
                       for u in keys for v in keys)
            probes.append(sites[:3])
    assert all(sum(w[i]*w[j] for w in probes)==(len(probes) if i==j else 0)
               for i in range(3) for j in range(3))
    return len(probes)


def scalar_sign_product(sites, word):
    value = 1
    for i in word:
        value *= sites[i]
    return value


if __name__ == '__main__':
    w, pairs, seq = level_three_control()
    print(f"{w} reduced/cyclic word controls, {pairs} positive Gram factorizations,"
          f" {seq} signed sequential losses and {weighted_pca_control()} weighted Walsh rows.")
    print(f"{outer_substitution_control()} signed-source and scalar-moment substitutions.")
