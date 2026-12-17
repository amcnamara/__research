"""Joint tests of an old-word polynomial at a public root measurement.

All site multipliers are public. The checker separately knows the answer
to compare actual agreement with a single common uniform raw substitute.
The two-site tests use the SAME local options at both evaluation points.
"""
from collections import Counter
from cmath import exp, pi
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random

from quantum_source_fingerprint import character, fwht

clauses = [(-1, 3, -5), (-2, -3, 5), (1, 3, -4), (-3, -4, -5),
           (2, 4, 5), (-2, 3, 4), (-1, -4, 5), (1, 4, -5),
           (-1, -2, 4), (1, -3, 5)]
n = 5
p, g = 19, 18
points = range(2*n, p)
N = len(points)
log = {pow(2, i, p): i for i in range(g)}
assert len(log) == g
angle = [exp(2j*pi*i/g) for i in range(g)]


def bit(x, i):
    return x >> i & 1


def address(x, a):
    return sum(log[a-2*i-bit(x, i)] for i in range(n)) % g


def options():
    # Rows correspond to exact cover items. Use a pair of opposite ports
    # per literal occurrence, one hit from each of the two participating sites.
    sites = [{b: [('variable', i)] for b in range(2)} for i in range(n)]
    trades = [[(i, 0, 1)] for i in range(n)]
    shifts = []
    for j, c in enumerate(clauses):
        site = {}
        for t in range(1, 8):
            site[t] = [('clause', j)]
        for r, literal in enumerate(c):
            i, negative = abs(literal)-1, int(literal < 0)
            for b in range(2):
                sites[i][b].append((j, r, b))
            for t in range(1, 8):
                site[t].append((j, r, 1 ^ negative ^ bit(t, r)))
            a = 7 ^ ((1 ^ negative) << r)
            trades[i].append((n+j, a, a ^ (1 << r)))
            s, t = (r+1) % 3, (r+2) % 3
            # One square fixing the r-th variable at true.
            shifts.append([(n+j, 7, 7 ^ (1 << s)),
                           (n+j, 1 << r, 7 ^ (1 << t))])
        sites.append(site)
    for change in trades + shifts:
        assert (Counter(v for i, b, _ in change for v in sites[i][b]) ==
                Counter(v for i, _, d in change for v in sites[i][d]))
    return sites, trades, shifts


def chosen(x):
    return ([bit(x, i) for i in range(n)] +
            [sum((bit(x, abs(l)-1) ^ int(l < 0)) << j
                 for j, l in enumerate(row)) for row in clauses])


def flat_check(sites, turns, squares):
    # In the formal zero configuration use 110+101+011 minus twice 111.
    def signed(x):
        result = Counter()
        for i, b in enumerate(chosen(x)):
            if i >= n and b == 0:
                for z in (3, 5, 6):
                    result[i, z] += 1
                result[i, 7] -= 2
            else:
                result[i, b] += 1
        return result

    for x in range(1 << n):
        vec = signed(x)
        cover = Counter()
        for (i, b), mass in vec.items():
            for v in sites[i][b]:
                cover[v] += mass
        assert set(cover.values()) == {1} and len(cover) == n+7*len(clauses)
        vec.subtract(signed(0))
        for i, trade in enumerate(turns):
            for j, b, d in trade:
                vec[j, b] += bit(x, i)
                vec[j, d] -= bit(x, i)
        for trade in squares:
            h = vec[trade[1][0], trade[1][1]]
            for j, b, d in trade:
                vec[j, b] -= h
                vec[j, d] += h
        assert not any(vec.values())


def residuals(sites, trades, seed):
    rng = Random(seed)
    masks = {}
    all_rows = sorted({v for site in sites for names in site.values() for v in names},
                      key=str)
    for a in points:
        potential = {key: (rng.randrange(g) if seed else 0) for key in all_rows}
        baseline = sum(potential.values()) % g
        res = [{b: ((log[a-2*i-b] if i < n else 0) -
                     sum(potential[v] for v in names)) % g
                for b, names in site.items()} for i, site in enumerate(sites)]
        for i, move in enumerate(trades):
            net = sum(res[j][d]-res[j][b] for j, b, d in move) % g
            assert net == (log[a-2*i-1]-log[a-2*i]) % g != 0
        masks[a] = baseline, res
    return masks


def masses(masks, a, b):
    x, left = masks[a]
    y, right = masks[b]
    counts = {(x, y): 1}
    for u, v in zip(left, right):
        fresh = Counter()
        for (c, d), count in counts.items():
            for z in u:
                fresh[(c+u[z]) % g, (d+v[z]) % g] += count
        counts = fresh
    assert sum(counts.values()) == (1 << n)*7**len(clauses)
    return counts


def hit_moments(seed, masks, x):
    # Average products with the real labels, the same fake raw word,
    # and two independent fake words. The last law is a negative test.
    target = {a: [address(t, a) for t in range(1 << n)] for a in points}
    real, fake, independent, maximal = 0, 0, 0, 0
    for a, b in product(points, repeat=2):
        dist = masses(masks, a, b)
        u, v = target[a], target[b]
        real += dist[u[x], v[x]]
        fake += sum(dist[w] for w in zip(u, v))
        independent += sum(dist[w] for w in product(u, v))
        maximal += max(dist.values())
        # Two binary masks at each point read one product agreement.
        t = (u[x], v[x])
        raw = {pow(2, z, p) for z in t}
        for y in raw:
            s = fwht([character(h, y) for h in range(32)])
            assert sum(t*t for t in s) == s[y]**2 == 1024
    total = N*N*sum(dist.values())
    assert fake*(1 << n) != independent
    assert real <= maximal and fake <= maximal*(1 << n)
    print('potentials', seed, 'actual', F(real, total),
          'shared', F(fake, total << n), 'independent',
          F(independent, total << (2*n)), 'joint max', F(maximal, total))

def spectral():
    # Selection can even inspect the characters to choose three sites.
    rho, K = F(3, 5), 7
    ratios = {a: [(log[a-2*i-1]-log[a-2*i]) % g for i in range(n)] for a in points}
    calls = active = simple_fail = 0
    sums = [0]*(K-1)
    s = 2
    for a, b, u, v in product(points, points, range(g), range(g)):
        power = [(x*u+y*v) % g for x, y in zip(ratios[a], ratios[b])]
        chosen = sorted(1-angle[i].real for i in power)[:3]
        # Repetition of a point is intentional.
        harmonics = [sum(angle[j*t % g] for j in power) for t in range(1, K)]
        for j, z in enumerate(harmonics):
            sums[j] += abs(z)**(2*s)
        if sum(chosen) < n*rho/(4*K*K):
            active += 1
            assert max(z.real for z in harmonics) >= n*rho/2-1e-12
            simple_fail += harmonics[0].real < n*rho/2-1e-12
        calls += 1
    for t in range(1, K):
        # Exact same-vector collision comparison by independent census of
        # all short multisets. Zero roots in the active set are allowed.
        count = 0
        for i, j in product(product(range(n), repeat=s), repeat=2):
            root_count = sum(t*(sum(ratios[a][x] for x in i) -
                                sum(ratios[a][x] for x in j)) % g == 0 for a in points)
            if sorted(i) == sorted(j):
                assert root_count == N
            else:
                assert root_count <= 2*t*s
            count += root_count**2
        assert abs(sums[t-1]-count*g*g) < .01
        assert F(count, N*N*n**(2*s)) <= F(factorial(s), n**s)+F(2*t*s, N)**2
    print('tuple characters', calls, 'adaptive escapes', active,
          'missed by first real part', simple_fail)
    assert active and simple_fail


def check():
    sites, trades, squares = options()
    flat_check(sites, trades, squares)
    x, = [y for y in range(1 << n) if min(chosen(y)[n:])]
    print('old', x, 'columns', sum(len(site) for site in sites),
          'balanced moves', len(trades), len(squares))
    for seed in (0, 310):
        masks = residuals(sites, trades, seed)
        for a in points:
            base, rows = masks[a]
            assert (base+sum(row[c] for row, c in zip(rows, chosen(x)))) % g == address(x, a)
        hit_moments(seed, masks, x)
    spectral()


if __name__ == '__main__':
    check()
