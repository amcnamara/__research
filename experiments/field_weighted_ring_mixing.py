"""Exact open-interval extrema and influences after integrating ternary spins."""
from fractions import Fraction
from itertools import combinations, product
from random import Random

from interior_selector_marginal import A, IDENTITY, mul

W = 3*A+1


def frozen(fields, demand, controls):
    out = IDENTITY
    for i,(field,control) in enumerate(zip(fields,controls)):
        is_demand = int(i == demand)
        kernel = [[field[s]*(A+int((s-control*t-is_demand)%3 == 0))
                   for t in range(3)] for s in range(3)]
        out = mul(out,kernel)
    weight = sum(out[j][j] for j in range(3))
    return weight,Fraction(out[0][0],weight)


def test_endpoints():
    rng = Random(97214)
    count = 0
    for m in range(2,9):
        for _ in range(5):
            fields = [rng.choice([(1,1,1),(1,2,2)]) for _ in range(m)]
            demand = rng.randrange(m)
            controls = {u:frozen(fields,demand,u)[1] for u in product(range(2),repeat=m)}
            few = [q for u,q in controls.items() if sum(1-b for b in u) <= 2]
            assert min(few) == min(controls.values()) and max(few) == max(controls.values())
            count += len(controls)
    return count


def test_load():
    rng = Random(13841)
    count = 0
    theta = Fraction(6,W-1)
    eta = Fraction((A+1)**2,A*A)-1
    for n,m in [(3,4),(4,6),(5,8)]:
        for _ in range(4):
            fields = [rng.choice([(1,1,1),(1,2,2),(2,1,4)]) for _ in range(m)]
            demand = rng.randrange(m)
            delta = [max(abs(Fraction(3*j,sum(f))-1) for j in f) for f in fields]
            clauses = [tuple((u,rng.randrange(2)) for u in rng.sample(range(n),2)) for _ in range(m)]
            weights = {}
            for x in range(1 << n):
                controls = [int(any(((x >> u)&1)==b for u,b in c)) for c in clauses]
                weights[x] = frozen(fields,demand,controls)[0]
            for v in range(n):
                occurrences = [i for i,c in enumerate(clauses) if any(u==v for u,_ in c)]
                load = 4*n*eta**m
                # Exact periodic geometric sums for the coefficient indexed by j modulo m.
                a = theta**m
                for e in occurrences:
                    for j in range(m):
                        coeff = theta**j*((1+j)/(1-a) + m*a/(1-a)**2)/(1-theta)
                        coeff += theta**(j+1)/((1-theta)**2*(1-a))
                        load += Fraction(4,W-1)*delta[(e-j)%m]*coeff
                def conditional(x):
                    x = x & ~(1 << v)
                    return Fraction(weights[x ^ (1 << v)],weights[x]+weights[x ^ (1 << v)])
                influences = [max(abs(conditional(x)-conditional(x ^ (1 << u)))
                                  for x in range(1 << n)) for u in range(n) if u != v]
                assert sum(influences) <= load
                count += len(influences)
    return count


if __name__ == '__main__':
    print(f'{test_endpoints()} frozen controls for exact extrema and {test_load()} '
          'exact integrated Boolean influences for the weighted load bound')
