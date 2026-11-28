"""Literal pair perturbations, matched shells and exact flattened Metropolis."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import comb

from signed_expander_passive_escape import regular_double, tiny_ring


def pair_checks():
    comparisons = 0
    for fields, expected in (((1, 2, 2), F(1109, 1637760)), ((1, 1, 1), F(1, 1536))):
        laws = []
        for control in (0, 1):
            value = [fields[u]*(341+(u == control*v)) for u, v in product(range(3), repeat=2)]
            laws.append([F(x, sum(value)) for x in value])
        distance = sum(abs(x-y) for x, y in zip(*laws))/2
        assert distance == expected < F(1, 1400)
        for length in (1, 2, 4):
            eta = F(1, 1024**length)
            rho = (1+2*eta)/(1-eta)
            bound = 1+(rho**2-1)/1400
            for a, b, shift1, shift2 in product(range(3), repeat=4):
                environment = [(1+eta*(3*(a == (u+shift1) % 3)-1)) *
                               (1+eta*(3*(v == (b+shift2) % 3)-1))
                               for u, v in product(range(3), repeat=2)]
                normalizers = [sum(x*y for x, y in zip(law, environment)) for law in laws]
                ratio = normalizers[1]/normalizers[0]
                assert 1/bound <= ratio <= bound
                comparisons += 1
    return comparisons


def matchings(side):
    permutations = []
    half = side**2
    for axis, offset in product(range(2), repeat=2):
        forward = []
        for i, j in product(range(side), repeat=2):
            to = ((i+2*j+offset) % side, j) if axis == 0 else (i, (j+2*i+offset) % side)
            forward.append(side*to[0]+to[1])
        backward = [0]*half
        for site, target in enumerate(forward):
            backward[target] = site
        permutations.extend((forward, backward))
    permutations.append(list(range(half)))
    for mapping in permutations:
        assert sorted(mapping) == list(range(half))
    edges = [(u, half+v) for mapping in permutations for u, v in enumerate(mapping)]
    assert Counter(edges) == Counter(regular_double(side)[1])
    return permutations


def shell_graph(side):
    n, edges = regular_double(side)
    half = n//2
    adjacency = [[] for _ in range(n)]
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)
    last = 0
    f = len(edges)
    losses = [0]*(1 << n)
    joint = Counter()
    shell_sums = Counter()
    for index in range(1 << n):
        word = index ^ (index >> 1)
        if index:
            bit = (last ^ word).bit_length()-1
            equal = sum((last >> bit ^ last >> j) & 1 == 0 for j in adjacency[bit])
            f += 9-2*equal
        weight = word.bit_count()
        left = (word & ((1 << half)-1)).bit_count()
        distance = half-abs(2*left-weight)
        assert distance == min((word ^ ((1 << half)-1)).bit_count(),
                               (word ^ (((1 << half)-1) << half)).bit_count())
        losses[word] = f
        joint[weight, distance, f] += 1
        shell_sums[weight] += f
        last = word
    for j in range(n+1):
        expected = F(j*(j-1)+(n-j)*(n-j-1), n*(n-1))*len(edges)
        assert F(shell_sums[j], comb(n, j)) == expected
        assert min(f for w, _, f in joint if w == j) == 9*abs(half-j)
    # Delete both proposed crossing sets and inspect the full reachable component.
    wall = (23*n+49)//50
    accessible = {0}
    queue = deque([0])
    while queue:
        word = queue.popleft()
        assert word.bit_count() < wall and 4*losses[word] >= 9*n
        for bit in range(n):
            child = word ^ (1 << bit)
            if child in accessible:
                continue
            j, cost = child.bit_count(), 4*losses[child]-9*n
            if j <= wall and abs(cost) <= 36 or j == wall and cost >= -36:
                continue
            accessible.add(child)
            queue.append(child)
    return len(losses), len(joint), len(accessible)


def flattened_ring():
    charts, terms = tiny_ring()
    weights = list(map(sum, charts))
    pi = [F(w, sum(weights)) for w in weights]
    shells = [sum(p for x, p in enumerate(pi) if x.bit_count() == j) for j in range(3)]
    nu = [p/(3*shells[x.bit_count()]) for x, p in enumerate(pi)]
    assert all(sum(q for x, q in enumerate(nu) if x.bit_count() == j) == F(1, 3)
               for j in range(3))
    assert sum(p*p/q for p, q in zip(pi, nu)) == 3*sum(s*s for s in shells) <= 3
    kernel = [[F(0)]*4 for _ in range(4)]
    for x in range(4):
        for b in (0, 1):
            y = x ^ (1 << b)
            kernel[x][y] = min(F(1), nu[y]/nu[x])/2
        kernel[x][x] = 1-sum(kernel[x])
    assert all(nu[x]*kernel[x][y] == nu[y]*kernel[y][x] for x, y in product(range(4), repeat=2))
    return terms


def constants():
    # Rational bounds on the large-size step, including wall rounding.
    for side in range(100, 501, 4):
        n = 2*side**2
        j = (23*n+49)//50
        t = F(j, n)
        assert t*t+(1-t)**2-F(1,2)-F(2,n) >= F(3,1000)
        assert j-9*(n//2-j) >= F(n,10)
    u = F(1, 2**95)
    assert F(3, 1400*1200)+20*u+726*u**2 < F(2, 10**6)
    assert F(9, 10**6)-F(2, 10**6) > F(1, 10**6)


if __name__ == "__main__":
    print("Local normalized bridge comparisons:", pair_checks())
    for s in (2, 3, 4, 8, 16):
        matchings(s)
    for s in (2, 3):
        print("Side", s, "word, joint-cell and reachable counts:", shell_graph(s))
    print("Boolean configurations in literal flattened ring:", flattened_ring())
    constants()
    print("Verified matching decomposition and rounded crossing constants")
