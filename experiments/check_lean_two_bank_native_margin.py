"""Reconstruct the sharp native loss certificate from binomial tail probabilities."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb
from itertools import product

N = 15
DENOM = 1 << 58
ORIGIN = F(27065987806868645, DENOM)
SLOPE = F(44814046060476615, DENOM)


def plus(a, b):
    result = a.copy()
    for key, value in b.items():
        result[key] = result.get(key, 0) + value
    return result


def times(a, b):
    result = defaultdict(int)
    for (i,j), left in a.items():
        for (k,l), right in b.items():
            result[i+k,j+l] += left * right
    return dict(result)


def scale(a, value):
    return {key: value*c for key,c in a.items()}


def power(a, n):
    value = {(0,0):1}
    for _ in range(n):
        value = times(value,a)
    return value


def binomial_tails(hit, miss):
    # Each coefficient records the total weight of concrete Bernoulli words.
    weights = [{(0,0):1}]
    for _ in range(N):
        values = [{} for _ in range(len(weights)+1)]
        for i, poly in enumerate(weights):
            values[i] = plus(values[i],times(poly,miss))
            values[i+1] = plus(values[i+1],times(poly,hit))
        weights = values
    for i in range(N-1,0,-1):
        weights[i] = plus(weights[i],weights[i+1])
    return weights[1:]


MASS = {(1,0):1,(0,1):1,(0,0):1}
LARGE = {(1,0):1,(0,1):1}
SMALL = {(1,0):1}


def raw_surface(s,t):
    def tails(direction,sign):
        hit = plus(MASS,scale(direction,sign))
        miss = plus(scale(MASS,3),scale(direction,-sign))
        return binomial_tails(hit,miss)
    surface = {}
    for left,right in zip(tails(LARGE,s),tails(SMALL,t)):
        surface = plus(surface,times(left,right))
    return surface


def evaluate(poly, r, s, w, degree=30):
    return sum(v*r**i*s**j*w**(degree-i-j) for (i,j),v in poly.items())


def literal_cost(x,y):
    def law(t):
        probability = (1+t)/4
        return [comb(N,i)*probability**i*(1-probability)**(N-i) for i in range(N+1)]
    first,second = law(x),law(y)
    return sum(first[i]*second[j]*min(i,j) for i,j in product(range(N+1),repeat=2))/30


def sym(x,y):
    return (literal_cost(x,y)+literal_cost(-x,-y))/2


def leading_opposite_loss():
    # Extract only the quadratic coefficients in the two critical-count probabilities.
    bases = [F(comb(N,i)*3**(N-i),4**N) for i in range(N+1)]
    linear = [F(4*i-N,3) for i in range(N+1)]
    quad = [F((4*i-N)**2-(8*i+N),18) for i in range(N+1)]
    return sum(bases[i]*bases[j]*min(i,j)*(quad[i]+quad[j]-linear[i]*linear[j])/30
               for i,j in product(range(N+1),repeat=2))


def triangle_certificate():
    all_keys = [(i,j) for i in range(31) for j in range(31-i)]
    left = scale(power(MASS,30),240*ORIGIN.numerator)
    quadratic = times(plus(power(LARGE,2),power(SMALL,2)),power(MASS,28))
    radix = 2**128
    report = []
    for sign in (1,-1):
        right = plus(plus(raw_surface(1,sign),raw_surface(-1,-sign)),scale(quadratic,120*SLOPE.numerator))
        slack = {key:right.get(key,0)-left.get(key,0) for key in all_keys}
        assert min(slack.values()) == 0 and len(slack)==496
        zeros = sum(v==0 for v in slack.values())
        assert zeros == (3 if sign==1 else 7)
        packed = []
        for side in (left,right):
            assert all(v>=0 for v in side.values()) and sum(side.values()) < radix
            code = evaluate(side,radix**31,radix,1)
            for i,j in all_keys:
                assert (code >> (128*(31*i+j))) % radix == side.get((i,j),0)
            packed.append(code.bit_length())
        for r,s,w in product(range(3), repeat=3):
            m = r+s+w
            if not m:
                continue
            x,y = F(r+s,m),F(sign*r,m)
            expected = (sym(x,y)-ORIGIN+SLOPE*(x*x+y*y)/2)*(60*4**30)*m**30
            assert evaluate(slack,r,s,w) == expected
        report.append((sign,zeros,packed))
    return report


def controls():
    assert leading_opposite_loss() == -SLOPE
    assert sym(F(0),F(0)) == ORIGIN
    assert sym(F(1),F(-1)) == 0 and sym(F(1),F(1)) == F(57414019,536870912)
    assert sym(F(1,3),F(-2,5)) == F(12018429980587122241620087949,160489808068608000000000000000)
    assert sym(F(1,3),F(2,5)) == F(30410897025399704874320694427,320979616137216000000000000000)
    grid = [F(i,8) for i in range(-8,9)]
    cache = {(x,y):literal_cost(x,y) for x,y in product(grid,repeat=2)}
    for x,y in product(grid,repeat=2):
        value = (cache[x,y]+cache[-x,-y])/2
        assert value == (cache[y,x]+cache[-y,-x])/2
        assert value >= ORIGIN-SLOPE*(x**2+y**2)/2
    native = ORIGIN-SLOPE/1024-F(1,2**54)
    assert native > F(3,32)+F(2,10**6)
    return len(cache),native,float(native),float(native-F(3,32))


if __name__ == "__main__":
    print("Triangle sign, zero coefficients, packed left and right bit lengths",triangle_certificate())
    print("Unequal-bias grid, exact native lower bound and cutoff margin",controls())
