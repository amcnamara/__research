"""Check the native quadratic matrix, its duals and its bipartite sign bound."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def matrix(n, clauses):
    a = [[0]*(n+1) for _ in range(n+1)]
    for scope, f in clauses:
        for k,i in enumerate(scope):
            a[0][i+1] += f[k]
            a[i+1][0] += f[k]
        for k,h in combinations(range(3),2):
            i,j = scope[k]+1, scope[h]+1
            a[i][j] += f[k]*f[h]
            a[j][i] += f[k]*f[h]
    return a


def multiply(a, vector):
    return [sum(x*y for x,y in zip(row,vector)) for row in a]


def form(a, vector):
    return sum(x*y for x,y in zip(vector,multiply(a,vector)))


def is_psd(a):
    a = [[Fraction(x) for x in row] for row in a]
    while a:
        pivot = a[0][0]
        if pivot < 0 or (pivot==0 and any(a[0])):
            return False
        a = [[a[i][j] - (a[i][0]*a[0][j]/pivot if pivot else 0)
              for j in range(1,len(a))] for i in range(1,len(a))]
    return True


def check_formulas():
    rng = Random(467)
    count = 0
    for n in range(3,8):
        scopes = list(combinations(range(n),3))
        for _ in range(5):
            cs = [(rng.choice(scopes),tuple(rng.choice((-1,1)) for _ in range(3)))
                  for _ in range(11)]
            a = matrix(n,cs)
            words = list(product((-1,1), repeat=n))
            values = []
            for w in words:
                violations = errors = 0
                for scope,f in cs:
                    match = sum(w[i]!=t for i,t in zip(scope,f))
                    violations += match==0
                    errors += match%2==0
                value = form(a,(1,)+w)
                assert value == 16*violations-4*errors
                values.append(abs(value))
                count += 1
            d = max(values)
            bipartite = max(sum(map(abs,multiply(a,(1,)+w))) for w in words)
            assert d <= bipartite <= 2*d
            diagonal = [sum(map(abs,row)) for row in a]
            for sign in (-1,1):
                dual = [[(diagonal[i] if i==j else 0) - sign*a[i][j]
                         for j in range(n+1)] for i in range(n+1)]
                assert is_psd(dual)
            assert d <= sum(diagonal)
    return count


def clique_control(k):
    # Taking all choices of the first and dummy signs retains just the desired pair.
    clauses = []
    dummy = 2*k
    for start,sign in ((0,1),(k,-1)):
        for a,b in combinations(range(start,start+k),2):
            for spin,spare in product((-1,1),repeat=2):
                clauses.append(((a,b,dummy),(spin,sign*spin,spare)))
    a = matrix(dummy+1,clauses)
    # The origin and dummy rows are zero, and each clique edge has weight four.
    assert not any(a[0]) and not any(a[-1])
    for i,j in combinations(range(2*k),2):
        expected = 4 if i<k and j<k else -4 if i>=k else 0
        assert a[i+1][j+1]==expected
    # By permutation symmetry, a sign word's two numbers of minuses determine both values.
    d = bipartite = 0
    for left,right in product(range(k+1), repeat=2):
        spins = [1]+[-1]*left+[1]*(k-left)+[-1]*right+[1]*(k-right)+[1]
        d = max(d, abs(form(a,spins)))
        bipartite = max(bipartite, sum(map(abs,multiply(a,spins))))
    assert d == 4*k*k and bipartite == 8*k*(k-1)
    return Fraction(bipartite,d)


if __name__ == "__main__":
    cases = check_formulas()
    ratios = [str(clique_control(k)) for k in (2,4,8,16)]
    print(f"{cases} native sign words, 50 rational PSD duals, clique ratios {', '.join(ratios)}")
