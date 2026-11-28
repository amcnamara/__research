"""Compute an s-sweep signed-cycle output probability by summing time columns."""
from fractions import Fraction
from functools import lru_cache
from itertools import product


def kernel_weights(odds):
    a, b = odds.numerator, odds.denominator
    base = 2*(a*a+b*b)
    return base, (2*a*a, base//2, 2*b*b)


def cycle_output_probability(start, output, schedules, twists, odds):
    """Bitmask endpoints, one proper color list per sweep, twist i on edge i to i+1."""
    n, s = len(twists), len(schedules)
    assert n >= 3 and odds > 0 and all(e in (0,1) for e in twists)
    assert 0 <= start < 1<<n and 0 <= output < 1<<n
    if s == 0:
        return Fraction(start == output)
    for c in schedules:
        assert len(c) == n and all(c[i]!=c[(i+1)%n] for i in range(n))
    base, one = kernel_weights(odds)
    columns = [[((start>>v)&1,) + middle + ((output>>v)&1,)
                for middle in product(range(2), repeat=s-1)] for v in range(n)]

    @lru_cache(maxsize=None)
    def factor(v,left,own,right):
        value = 1
        for j,c in enumerate(schedules,1):
            u, w = (v-1)%n, (v+1)%n
            count = ((left[j if c[u]<c[v] else j-1] ^ twists[u]) +
                     (right[j if c[w]<c[v] else j-1] ^ twists[v]))
            value *= one[count] if own[j] else base-one[count]
        return value

    mass = 0
    for first,second in product(columns[0],columns[1]):
        table = {(first,second): 1}
        for v in range(1,n-1):
            upcoming = {}
            for (left,own),weight in table.items():
                for right in columns[v+1]:
                    key = (own,right)
                    upcoming[key] = upcoming.get(key,0) + weight*factor(v,left,own,right)
            table = upcoming
        for (left,last),weight in table.items():
            mass += weight*factor(n-1,left,last,first)*factor(0,last,first,second)
    return Fraction(mass,base**(n*s))


def direct_distribution(start,schedules,twists,t):
    """Independent forward bit updates for the finite controls."""
    n = len(twists)
    weights = [int(x==start) for x in range(1<<n)]
    base, one = kernel_weights(t)
    for c in schedules:
        for v in sorted(range(n),key=c.__getitem__):
            mask = 1<<v
            for x in range(1<<n):
                if x & mask:
                    continue
                left, right = (v-1)%n, (v+1)%n
                good_one = ((x>>left & 1) ^ twists[left]) + ((x>>right & 1) ^ twists[v])
                prev = weights[x]+weights[x|mask]
                weights[x] = prev*(base-one[good_one])
                weights[x|mask] = prev*one[good_one]
    return [Fraction(w,sum(weights)) for w in weights]


if __name__ == '__main__':
    cases = 0
    for n in (3,4,5):
        first = [i%2 for i in range(n)]
        if n%2:
            first[-1]=2
        orders = [first, [-v for v in first], first[1:]+first[:1]]
        for start, twists, t in product((0,3), ([0]*n, [1]+[0]*(n-1)), (Fraction(1,4),Fraction(3,4))):
            for s in (1,2,3):
                exact = direct_distribution(start,orders[:s],twists,t)
                assert exact == [cycle_output_probability(start,x,orders[:s],twists,t)
                                 for x in range(1<<n)]
                cases += len(exact)
    print(f"Verified {cases} exact output probabilities for changing schedules and both cycle parities.")
