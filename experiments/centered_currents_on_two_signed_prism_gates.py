"""Positive currents for a projected exact-one gate pair and the centered product obstruction."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from random import Random


TRIANGLE = ((0,1),(0,2),(1,2))


def inverse_fourth_root_coin(weight, rng):
    """Sample the event weight * U^4 < 1 without rounding U or taking a root."""
    if type(weight) is not int or weight < 1:
        raise ValueError("expected a positive integer weight")
    scale, numerator = 1, 0
    while True:
        if weight*(numerator+1)**4 <= scale**4:
            return True
        if weight*numerator**4 >= scale**4:
            return False
        numerator = 2*numerator + rng.getrandbits(1)
        scale *= 2


def current_support(weight, rng, stats):
    """Return the three edges with positive integer current, after conditioning on empty sources."""
    while True:
        stats["current proposals"] += 1
        support = 0
        odd = 0
        for i in range(3):
            if inverse_fourth_root_coin(weight,rng):
                continue
            support |= 1 << i
            if rng.getrandbits(1) or inverse_fourth_root_coin(weight,rng):
                odd |= 1 << i
        if odd in (0,7):
            return support


def endpoints_connected(mask):
    return bool(mask & 1 or mask & 6 == 6)


def centered_connection(rng, stats):
    """The centered a,c measurement for the aligned block, using two independent currents."""
    first = current_support(7,rng,stats)
    second = current_support(7,rng,stats)
    return endpoints_connected(first | second)


def draw_block(sign, rng, stats):
    """Color the augmented current components and then choose the private completion."""
    if sign not in (0,1):
        raise ValueError("invalid port sign")
    while True:
        stats["colored proposals"] += 1
        edges = current_support(2,rng,stats)
        for k in range(3):
            if not edges & (1 << k) and not inverse_fourth_root_coin(2,rng):
                edges |= 1 << k
        # Ghost 0 has color zero. With two or more edges the triangle is connected.
        if edges.bit_count() >= 2:
            a = c = 0
        elif edges == 4:
            a = c = rng.getrandbits(1)
        else:
            a = 0 if edges & 1 else rng.getrandbits(1)
            c = 0 if edges & 2 else rng.getrandbits(1)
        if not sign or not (a and c):
            break
    if a == c == 0:
        x = rng.getrandbits(1)
    else:
        x = int(sign and c)
    return a,1-a-x,c,1-c-(x^sign),x


def ground_words(sign):
    return tuple((a,b,c,d,x) for a,b,c,d,x in product((0,1),repeat=5)
                 if a+b+x == 1 and c+d+(x^sign) == 1)


def relation_report(sign, order):
    """Exhaust all global polarity choices for centered probabilities or their squares."""
    words = ground_words(sign)
    trials = []
    radius = ((Fraction(33,1000),Fraction(35,1000)),
              (Fraction(56,1000),Fraction(44,1000)))[sign][order-1]
    # Reserve 1/100000 for thermal perturbation of each target.
    error = radius + Fraction(1,100000)
    for mask in product((0,1),repeat=5):
        oriented = [tuple(a^b for a,b in zip(w,mask,strict=True))+(0,) for w in words]
        q = [[Fraction(sum(w[i]==w[j] for w in oriented),len(words))**order
              for j in range(6)] for i in range(6)]
        tests = [(q[i][k],q[j][k],q[i][j]) for i,j,k in permutations(range(6),3)]
        assert any((x-error)*(y-error)>z+error and min(x,y)>error for x,y,z in tests)
        trials.append(max(x*y-z for x,y,z in tests))
    return min(trials),radius


def exact_triangle(weight):
    """Compute connection by inclusion and exclusion on absent-edge events of two currents."""
    # Sum the weight of pairs of currents avoiding all edges in S, divided by the square
    # of the unrestricted current sum. For nonempty S only the all-even cycle type remains.
    # Work in Q(sqrt(weight)), with (a,b) denoting a + b sqrt(weight).
    def mul(x,y):
        a,b = x
        c,d = y
        return a*c + weight*b*d, a*d + b*c
    def power(pair,n):
        out = (1,0)
        for _ in range(n):
            out = mul(out,pair)
        return out
    # cosh(J)^2 = (2 + (w+1)/sqrt(w))/4; unrestricted squared sum = (w+3)^2/(16 sqrt(w)).
    cosh2 = (Fraction(1,2), Fraction(weight+1,4*weight))
    inverse = (0,Fraction(16,(weight+3)**2))
    def avoid(k):
        return mul(power(cosh2,3-k),inverse)
    # Disconnection of 0 from 1 means edge 01 and one of 02,12 are both absent.
    connection = tuple(x-2*y+z for x,y,z in zip((1,0),avoid(2),avoid(3),strict=True))
    assert connection == (Fraction(weight-1,weight+3)**2,0)
    return connection[0]


def controls():
    for w in range(1,65):
        exact_triangle(w)
    rng = Random(719311)
    for sign in (0,1):
        legal = ground_words(sign)
        assert len(legal) == 5-sign
        counts = Counter((a,c) for a,b,c,d,x in legal)
        assert [counts[p] for p in product((0,1),repeat=2)] == [2,1,1,1-sign]
        stats = Counter()
        draws = Counter(draw_block(sign,rng,stats) for _ in range(10000))
        assert set(draws) == set(legal)
        print("sign, exact centered/squared GKS gap and tested error, finite draws, work",
              sign,relation_report(sign,1),relation_report(sign,2),dict(draws),dict(stats))
    stats = Counter()
    successes = sum(centered_connection(rng,stats) for _ in range(10000))
    print("positive centered triangle connection, finite hits and work",exact_triangle(7),successes,dict(stats))
    assert exact_triangle(2) == Fraction(1,25) and exact_triangle(7) == Fraction(9,25)


if __name__ == "__main__":
    controls()
