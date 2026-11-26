"""Exact tests for physical spin pins, soft fields and read-only clause probes."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random


A = 341
W = 3*A+1


def transfer(c, d, base=A):
    return [[base+int((s-c*t) % 3 == d) for t in range(3)] for s in range(3)]


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def segments():
    cases = 0
    for length in range(1, 5):
        for truth in product(range(2), repeat=length):
            j = truth.index(0)+1 if 0 in truth else length
            for demand in product(range(3), repeat=length):
                matrix = [[int(a == b) for b in range(3)] for a in range(3)]
                for c, d in zip(truth, demand):
                    matrix = multiply(matrix, transfer(c,d))
                for left, right in product(range(3), repeat=2):
                    preferred = sum(demand[:j]) + (right if all(truth) else 0)
                    coef = 3*(left == preferred % 3)-1
                    assert 3*matrix[left][right] == W**length + coef*W**(length-j)
                    cases += 1
    return cases


def clause_value(clause, x):
    return int(any(((x >> (abs(lit)-1)) & 1) == (lit>0) for lit in clause))


def physical_sum(truth, demand, fields):
    total = 0
    for spins in product(range(3), repeat=len(truth)):
        total += prod(fields[i][s] * (A + (((s - truth[i]*spins[(i+1)%len(truth)]) % 3)
                                           == demand[i])) for i, s in enumerate(spins))
    return total


def soft_field_tests():
    rng = Random(732)
    n, m = 4, 4
    for _ in range(36):
        clauses = [[rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randrange(4))]
                   for _ in range(m)]
        fields = [rng.choice([(1,1,1), (0,0,1), (1,5,8), (6,3,2), (1,2,1)])
                  for _ in range(m)]
        demand = [1,0,0,0]
        averages = [Fraction(sum(h),3) for h in fields]
        alpha = [1-Fraction(min(h), mean) for h,mean in zip(fields,averages)]
        scale = W**m * prod(averages)
        values = []
        for x in range(1 << n):
            truth = [clause_value(clause,x) for clause in clauses]
            direct = physical_sum(truth,demand,fields)
            matrix = [[int(a == b) for b in range(3)] for a in range(3)]
            for c,d,h in zip(truth,demand,fields):
                t = transfer(c,d)
                t = [[entry*weight for entry in row] for row,weight in zip(t,h)]
                matrix = multiply(matrix,t)
            assert direct == sum(matrix[i][i] for i in range(3))
            values.append(direct/scale)
        norm = sum(abs(sum((-1)**((x & s).bit_count())*value
                           for x, value in enumerate(values))) for s in range(1 << n))/(1 << n)
        assert norm <= (1 + Fraction(2,W)**m)*prod(1 + 7*a/W for a in alpha)
        assert min(values) >= (1 - Fraction(1,W)**m)*prod(1 - a/W for a in alpha)
    return 36


def field_mul(a,b):
    # F_16 with modulus x^4+x+1.
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return value


def field_trace(a):
    value = 0
    for _ in range(4):
        value ^= a
        a = field_mul(a,a)
    assert value in (0,1)
    return value


def bias_test(n=7):
    sample = []
    for a,b in product(range(16), repeat=2):
        power = 1
        word = 0
        for i in range(n):
            word |= field_trace(field_mul(b,power)) << i
            power = field_mul(power,a)
        sample.append(word)
    max_bias = max(abs(sum((-1)**((x&s).bit_count()) for x in sample))
                   for s in range(1,1 << n))
    assert Fraction(max_bias,len(sample)) <= Fraction(n-1,16)
    return Fraction(max_bias,len(sample))


def observed_probe():
    cases = 0
    for c in (0,1):
        for uniform in (False,True):
            left = 2 if uniform else 1
            incoming_d = int(uniform)
            weights = [transfer(1,incoming_d)[left][u] * transfer(c,0)[u][2]
                       for u in range(3)]
            assert sum(weights) == A*(3*A+2)
            assert Fraction(weights[2],sum(weights)) == Fraction(A+c,3*A+2)
            cases += 1
    # Actual gated 2-bit models, true iff t=1 and the original chosen condition holds,
    # with one valid default on t=0.
    q = Fraction(A,A+1)
    r = 1800
    assert 4*q**r < Fraction(1,16)
    for extra in (None, (-2,-1), (-2,1)):
        clauses = [(2,-1),(-2,1)]
        if extra:
            clauses.append(extra)
        branch = [Fraction(), Fraction()]
        true_counts = [0,0]
        for x in range(4):
            t = x >> 1
            misses = sum(1-clause_value(cl,x) for cl in clauses)
            branch[t] += q**(r*misses)
            true_counts[t] += int(misses == 0)
        assert true_counts[0] == 1
        posterior = branch[1]/sum(branch)
        assert posterior >= Fraction(16,33) if true_counts[1] else posterior <= Fraction(1,17)
        cases += 1
    return cases


def reweighted_segments():
    rng = Random(302)
    entries = traces = 0
    for length in range(1,5):
        fields = [[rng.randrange(7,13) for _ in range(3)] for _ in range(length)]
        sizes = list(map(sum,fields))
        rho_sq = [Fraction(sum(w*w for w in row) - sum(row[i]*row[j] for i in range(3)
                          for j in range(i+1,3)), size*size) for row,size in zip(fields,sizes)]
        assert max(rho_sq) < Fraction(1,4)
        for truth in product(range(2),repeat=length):
            m = [[int(a == b) for b in range(3)] for a in range(3)]
            for c,field in zip(truth,fields):
                kernel = [[field[(a-c*b)%3] for b in range(3)] for a in range(3)]
                m = multiply(m,kernel)
            denominator = prod(sizes)
            prefix = truth.index(0)+1 if 0 in truth else length
            for a,b in product(range(3),repeat=2):
                correction = Fraction(3*m[a][b],denominator)-1
                assert correction**2 <= 4*prod(rho_sq[:prefix])
                entries += 1
            trace = Fraction(sum(m[i][i] for i in range(3)),denominator)
            assert trace == 1 if not all(truth) else (trace-1)**2 <= 4*prod(rho_sq)
            traces += 1
    return entries,traces


def local_influence():
    ratio = Fraction(A+1,A)
    one = (ratio-1)/(ratio+1)
    assert one == Fraction(1,683) and 4*170*one < 1 < 4*171*one
    prior = [ratio/(ratio+1),1/(ratio+1)]
    new = [prior[0]/ratio,prior[1]*ratio]
    assert sum(abs(a-b) for a,b in zip(prior,new))/2 == one
    cases = 0
    for unary in [(1,3,7),(0,1,5),(321,2,1)]:
        for old,new in product(product((A,A+1),repeat=3),repeat=2):
            u = [a*b for a,b in zip(unary,old)]
            v = [a*b for a,b in zip(unary,new)]
            tv = sum(abs(Fraction(a,sum(u))-Fraction(b,sum(v))) for a,b in zip(u,v))/2
            assert tv <= one
            cases += 1
    return cases


if __name__ == '__main__':
    print('endpoint-resolved segment tests', segments())
    print('rational field, direct contraction and Walsh-norm tests', soft_field_tests())
    print('maximum measured small bias at n=7, Q=16', bias_test())
    print('exact probe and original-temperature branch tests', observed_probe())
    print('reweighted Fourier prefix bounds and full traces', reweighted_segments())
    print('three-state conditional influences', local_influence())
