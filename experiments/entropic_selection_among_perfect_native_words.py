"""Exact finite defect coefficients and a compiler-constant remainder test."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

ROWS = [(0, 1, 2), (0, 3, 4)]


def fixture(k, w, t):
    occurrences = defaultdict(list)
    ports = []
    batches = []
    for clause in ROWS:
        first = len(ports)
        for variable in clause:
            occurrences[variable].append(len(ports))
            ports.append(variable)
        for sign in range(2):
            batches.extend(combinations([2 * j + sign for j in range(first, first + 3)], 2))
    for group in occurrences.values():
        for a, b in product(group, repeat=2):
            batches += [(2*a, 2*b + 1)] * (w // len(group))
    used = Counter()
    edges = []
    for a, b in batches:
        for _ in range(t):
            shift = used[a, b]
            assert shift < k
            edges.extend((a*k+i, b*k+(i+shift) % k) for i in range(k))
            used[a, b] += 1
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    assert set(Counter(v for edge in edges for v in edge).values()) == {(w+2)*t}
    return ports, edges


def exact_coefficients(k, w, t):
    ports, edges = fixture(k, w, t)
    n = 12*k
    neighbors = [set() for _ in range(n)]
    for a,b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    first = set()
    second = [set(), set()]
    by_type = Counter()
    comparisons = 0
    scale = 1 << (2*(w+2)*t)
    for word in product((0, 1), repeat=5):
        if any(len({word[i] for i in row}) == 1 for row in ROWS):
            continue
        minority = [word[a] == word[b] for _,a,b in ROWS]
        mixed = int(sum(minority) == 1)
        by_type[mixed] += 1
        sync = [word[v] ^ sign for v in ports for sign in range(2) for _ in range(k)]
        def gain(subset):
            # Measure exactly the affected physical cut edges. Each edge leaving
            # the flipped set is counted once and each internal edge is ignored.
            return sum(1 if sync[a] == sync[b] else -1 for a in subset
                       for b in neighbors[a] if b not in subset)
        singles = sum(1 << (2*(w+2)*t + gain((v,))) for v in range(n))
        pairs = 0
        for a,b in combinations(range(n), 2):
            pairs += 1 << (2*(w+2)*t + gain((a,b)))
            comparisons += 1
        c1 = Fraction(singles, scale)
        first.add(c1)
        second[mixed].add(Fraction(pairs, scale) - c1*c1/2)
    assert by_type == {0:10, 1:8} and len(first) == 1
    assert all(len(values) == 1 for values in second)
    actual = next(iter(second[0])) - next(iter(second[1]))
    r = Fraction(1, 2**(w*t))
    u = Fraction(1, 2**((w+2)*t))
    assert actual == Fraction(3,2)*w*t*k*(r-u)**2 > 0
    return comparisons


def check_remainder():
    w,t = 40,256
    degree = (w+2)*t
    r = Fraction(1, 2**(w*t))
    # B=(.45 W-2)T is integral at this choice.
    b = (9*w//20-2)*t
    large_ratio = Fraction(degree**2,2**b)
    large_per_site = large_ratio**6 / (degree**2*(1-large_ratio))
    inv_radius = 2000*(degree+1)**3*r
    small_per_site = inv_radius**3 / (1-inv_radius)
    second_gap_per_site = Fraction(w*t,8)*(r-r/Fraction(2**(2*t)))**2
    assert 4*(small_per_site + large_per_site) < second_gap_per_site


if __name__ == '__main__':
    tested = [exact_coefficients(6,4,1), exact_coefficients(8,4,2)]
    check_remainder()
    print('Two-site flip weights checked, all 18 perfect phases per fixture:', *tested)
    print('Uniform mixed mass 4/9 and strict second-order domination verified.')
