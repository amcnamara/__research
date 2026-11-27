"""Check raw clause marginals and the color-cycle criterion with integer arithmetic."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb


def latin(k):
    return [(a, k+b, 2*k+(a+b) % k) for a, b in product(range(k), repeat=2)]


def link_edges(triples, c, hosts):
    edges = []
    for i, u in enumerate(hosts):
        for t in triples:
            if t != c and u in t:
                a, b = sorted(set(t) - {u})
                assert a not in c and b not in c
                edges.append((a, b, i))
    return edges


def span_contains(vectors, target):
    basis = {}
    for v in vectors:
        while v:
            j = v.bit_length()-1
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    while target and target.bit_length()-1 in basis:
        target ^= basis[target.bit_length()-1]
    return target == 0


def cycle_failure(edges, count, n):
    columns = [1 << a | 1 << b | 1 << (n+i) for a, b, i in edges]
    return span_contains(columns, ((1 << count)-1) << n)


def check_cycles():
    total = 0
    for k in range(2, 12):
        triples = latin(k)
        for c in triples:
            for size in (2, 3):
                for hosts in combinations(c, size):
                    edges = link_edges(triples, c, hosts)
                    bad = cycle_failure(edges, size, 3*k)
                    assert bad == (size == 3 and k % 2 == 0)
                    if k <= 4:
                        bad_brute = False
                        for bits in product(range(2), repeat=len(edges)):
                            boundary = colors = 0
                            for take, (a, b, i) in zip(bits, edges):
                                if take:
                                    boundary ^= 1 << a | 1 << b
                                    colors ^= 1 << i
                            bad_brute |= boundary == 0 and colors == (1 << size)-1
                        assert bad == bad_brute
                    total += 1
    return total


@lru_cache(None)
def expectation_scaled(means):
    """Means are signed halves; multiply the majority expectation by 4**D."""
    distribution = [1]
    for twice_mean in means:
        next_dist = [0]*(len(distribution)+1)
        for score, count in enumerate(distribution):
            next_dist[score] += count*(2-twice_mean)
            next_dist[score+1] += count*(2+twice_mean)
        distribution = next_dist
    return sum(count*((2*j > len(means)) - (2*j < len(means)))
               for j, count in enumerate(distribution))


def check_majority(k, triples):
    n = 1+max(v for c in triples for v in c)
    incidence = defaultdict(list)
    for j, c in enumerate(triples):
        for v in c:
            incidence[v].append((j, tuple(i for i in c if i != v)))
    d = max(map(len, incidence.values()))
    scale = 4**d
    slopes = [(-2, -1, 0, 1, 2)[j % 5] for j in range(len(triples))]
    sums = [defaultdict(int) for _ in triples]
    mark_cases = 0
    for inputs in product((-1, 0, 1), repeat=n):
        means = []
        for v, bit in enumerate(inputs):
            if bit:
                means.append(scale*bit)
                continue
            args = [slopes[j]*inputs[a]*inputs[b] for j, (a,b) in incidence[v]
                    if inputs[a] and inputs[b]]
            means.append(expectation_scaled(tuple(sorted(args+[0]*(d-len(args))))))
        for j, c in enumerate(triples):
            a, b, h = (means[v] for v in c)
            for idx, value in enumerate((a,b,h,a*b,b*h,h*a,a*b*h)):
                sums[j][idx] += value
        mark_cases += 1
    # The mark pattern and the unmarked input spins have a ternary uniform law.
    influence_den = 2**(2*(d//2))
    influence_num = comb(2*(d//2), d//2)
    for j, row in enumerate(sums):
        assert all(row[a]==0 for a in range(6))
        assert row[6]*9*2*influence_den == mark_cases*scale**3*4*influence_num*slopes[j]
    return mark_cases, 7*len(sums)


def check_pin_geometry():
    # The finite existence proof uses 20 slopes. Check the two numerical
    # assertions on its actual slope set, without enumerating its signing.
    slopes = [1 << i for i in range(20)]
    for a,b,c in product(slopes, repeat=3):
        if a+b == 2*c:
            assert a == b == c
    assert 8*7**20 < 8**20
    counted = 0
    for word in product(range(2),repeat=5):
        if len(set(word)) > 1:
            assert any(a and not b for a,b in zip(word,word[1:]+word[:1]))
        counted += 1
    return counted


if __name__ == "__main__":
    print("Latin link-cycle decisions:", check_cycles())
    print("Ternary seed rows and local moments (cyclic Latin order 3):",
          check_majority(3, latin(3)))
    print("Ternary seed rows and local moments (overlapping tree):",
          check_majority(2, [(0,1,2),(0,3,4),(1,5,6)]))
    print("Copy cycle assignments:", check_pin_geometry())
