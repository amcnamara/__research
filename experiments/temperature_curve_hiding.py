"""Source-coupled parity cycles, exact reset bridges and physical factorization."""
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from interior_selector_marginal import A, IDENTITY, mul, trace_chain


def energy_curves():
    rng = Random(631225)
    cases = 0
    for m in range(3,8):
        for _ in range(3):
            penalties = [Fraction(rng.randrange(1,4),rng.randrange(2,5)) for _ in range(m)]
            # Arbitrary positive (and sometimes pinned, zero) payload weights.
            payloads = [(tuple(rng.randrange(2) for _ in range(m)), rng.randrange(9))
                        for _ in range(12)]
            center = prod(1+w for w in penalties)*sum(v for _,v in payloads)
            offset = prod(1-w for w in penalties)*sum(v*(-1)**sum(s) for s,v in payloads)
            for odd in (0,1):
                actual = 0
                for z in product(range(2),repeat=m):
                    for s,v in payloads:
                        bad = [z[i]^z[(i+1)%m]^s[i]^(odd and i==0) for i in range(m)]
                        actual += v*prod(penalties[i] for i,b in enumerate(bad) if b)
                assert actual == center+(-1)**odd*offset
                cases += 1
    return cases


def transfer(control, demand, field):
    return [[field[s]*(A+int((s-control*t-demand)%3==0)) for t in range(3)]
            for s in range(3)]


def sum_resets(demand):
    terms = [mul(transfer(b,0,(1,1,1)), transfer(1-b,demand,(1,1,1))) for b in (0,1)]
    return [[terms[0][i][j]+terms[1][i][j] for j in range(3)] for i in range(3)]


def physical():
    bridge, exceptional = (sum_resets(d) for d in range(2))
    for mat in (bridge,exceptional):
        assert all(len(set(row))==1 for row in mat)
    q = [row[0] for row in bridge]
    assert q[0]>q[1]==q[2]
    z = [(5*A+1)*sum(q),5*A*sum(q)+q[0]+4*q[1]]
    assert z[1]-z[0] == 2*q[1]
    fixed = mul(transfer(1,0,(1,2,2)),exceptional)
    fixed_sum = sum(fixed[i][i] for i in range(3))
    checks = 0
    for n in range(1,5):
        for word in product(range(2),repeat=n):
            total = 0
            for controls in product(range(2),repeat=n+1):
                factors = []
                for i,v in enumerate((*word,1)):
                    factors.extend([transfer(v,0,(1,2,2)),transfer(controls[i],0,(1,1,1)),
                                    transfer(1-controls[i],int(i==n),(1,1,1))])
                total += trace_chain(factors)
            assert total == fixed_sum*prod(z[v] for v in word)
            checks += 1
    return checks


if __name__ == '__main__':
    print(f'{energy_curves()} exact coupled temperature curves and '
          f'{physical()} entire rings with explicitly summed reset bits')
