"""Replication generators, binary markings, eventual divisibility and integer bag gluing."""

from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random


def basis(g):
    terms = [1]
    while 2*sum(terms) <= g:
        terms.append(sum(terms))
    r = g - sum(terms)
    if r:
        subset = [terms[0]] + terms[2:]
        assert sum(v for v in subset if v & r) == r
        terms.append(r)
    assert sum(terms) == g
    return terms


def contains(coins, k):
    reach = [True] + [False]*k
    for s in range(1, k+1):
        reach[s] = any(c <= s and reach[s-c] for c in coins)
    return reach[k]


def markings(values, target):
    n = len(values)
    c = 1+target+n*max(values)
    low = [(c*(n+1)**i, c*(n+1)**i+v) for i, v in enumerate(values)]
    marks = sum(x for x, _ in low)+target
    d = marks+n*max(y for _, y in low)+1
    coins = [d+x for pair in low for x in pair]
    k = n*d+marks
    expected = any(sum(v for v, b in zip(values, bits) if b) == target for bits in product(range(2), repeat=n))
    # Enumerate all selections with n terms independently, allowing repeated marks.
    totals = {0}
    for _ in range(n):
        totals = {z+v for z in totals for v in coins}
    assert (k in totals) == expected
    return len(totals)


def glue(before, after):
    left = Counter(before)
    right = Counter(after)
    assert Counter(v[-1] for v in before) == Counter(v[0] for v in after)
    result = Counter()
    while left:
        a = next(iter(left))
        b = next(v for v in right if v[0] == a[-1])
        t = min(left[a], right[b])
        result[a+b[1:]] += t
        left[a] -= t
        right[b] -= t
        if not left[a]:
            del left[a]
        if not right[b]:
            del right[b]
    assert not right
    return result


if __name__ == '__main__':
    for g in range(1, 1001):
        assert len(basis(g)) <= 2+g.bit_length()
    tests = 0
    for a, b in combinations(range(2, 12), 2):
        u, v = basis(a), basis(b)
        for k in range(1, 42):
            # Group scales are multiples of 1/k, by the unit states.
            admissible = any(sum(u)*i + sum(v)*j == k for i in range(k//a+1) for j in range(k//b+1))
            assert admissible == contains([a,b], k)
            tests += 1
        d = gcd(a, b)
        for k in range(a*b, a*b+12):
            assert contains([a, b], k) == (k % d == 0)
        if d == 1:
            assert not contains([a,b], a*b-a-b)
    marked = sum(markings(v, t) for v in ((1, 2, 4), (3, 3, 7), (2, 5, 8, 9)) for t in range(sum(v)+2))
    rng = Random(44289)
    for _ in range(150):
        words = [tuple(rng.randrange(2) for _ in range(5)) for _ in range(rng.randrange(1, 40))]
        glued = glue([v[:3] for v in words], [v[2:] for v in words])
        for i in range(5):
            assert sum(t for a, t in glued.items() if a[i]) == sum(w[i] for w in words)
    print('1000 compressed generators;', tests, 'clock replications;', marked,
          'marked totals; 150 exact bag-gluing comparisons')
