"""Exact repeated-sweep, pinned equilibrium, independent-cone and source-mixture controls."""

from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, prod

from sampler_local_views import greedy_colors, mgg_edges


def adjacency(n, edges):
    nbr = [[] for _ in range(n)]
    for a, b in edges:
        assert a != b
        nbr[a].append(b)
        nbr[b].append(a)
    return nbr


def layers(nbr, colors):
    assert all(colors[i] != colors[j] for i, ns in enumerate(nbr) for j in ns)
    return [tuple(i for i in range(len(nbr)) if colors[i] == c) for c in sorted(set(colors))]


def heat(d, j, t):
    return t**(d-j)/(t**j+t**(d-j))


def comparison_constants(nbr, t):
    degrees = {len(ns) for ns in nbr}
    p = min(heat(d, 0, t) for d in degrees)
    kappa = min(heat(d, j+1, t)-heat(d, j, t) for d in degrees for j in range(d))
    assert p > 0 and 0 < kappa < 1
    return p, kappa


def exact_sweeps(nbr, schedule, t, sweeps, initial=None):
    """Use one common integer denominator per site update on the full state space."""
    size = 1 << len(nbr)
    weights = [1]+[0]*(size-1) if initial is None else list(initial)
    heat_tables = {}
    for d in {len(ns) for ns in nbr}:
        rates = [heat(d, j, t) for j in range(d+1)]
        base = lcm(*(a.denominator for a in rates))
        heat_tables[d] = base, [int(base*a) for a in rates]
    for group in schedule*sweeps:
        for i in group:
            ns = nbr[i]
            base, counts = heat_tables[len(ns)]
            mask = 1 << i
            for start in range(0, size, mask*2):
                for x in range(start, start+mask):
                    j = sum(x >> u & 1 for u in ns)
                    total = weights[x]+weights[x+mask]
                    weights[x] = total*(base-counts[j])
                    weights[x+mask] = total*counts[j]
    return weights


def joint(weights, sites):
    marginal = dict.fromkeys(product(range(2), repeat=len(sites)), 0)
    for x, w in enumerate(weights):
        marginal[tuple(x >> i & 1 for i in sites)] += w
    norm = sum(marginal.values())
    return {y: F(w, norm) for y, w in marginal.items()}


def equilibrium(n, edges, t):
    m = len(edges)
    powers = [t.numerator**j * t.denominator**(m-j) for j in range(m+1)]
    return [powers[sum((x >> i ^ x >> j) & 1 for i, j in edges)] for x in range(1 << n)]


def update_cone(center, schedule, nbr, sweeps):
    """Return update events that can influence the final center, down to the fixed initial state."""
    needed = {center}
    events = set()
    for layer, group in reversed(list(enumerate(schedule*sweeps))):
        sampled = needed.intersection(group)
        events.update((layer, i) for i in sampled)
        needed.difference_update(sampled)
        needed.update(j for i in sampled for j in nbr[i])
    return events


def cycle_fixture(multiplicities):
    n = len(multiplicities)
    edges = [(i, (i+1)%n) for i, times in enumerate(multiplicities) for _ in range(times)]
    return edges, adjacency(n, edges)


def cycle_marginals(nbr, schedule, t, sweeps):
    """An exact first-moment recursion, allowing unequal multiplicities on the two neighbors."""
    means = [F(0)]*len(nbr)
    for group in schedule*sweeps:
        for i in group:
            j, k = sorted(set(nbr[i]))
            d = len(nbr[i])
            p = heat(d, 0, t)
            a, b = (heat(d, nbr[i].count(v), t)-p for v in (j, k))
            assert heat(d, d, t) == p+a+b
            means[i] = p+a*means[j]+b*means[k]
    return means


def cycle_stationary(multiplicities, centers, t):
    """Integrate each intervening segment by its two transfer eigenvalues."""
    n = len(multiplicities)
    assert centers == sorted(centers)
    segments = []
    for i, src in enumerate(centers):
        gap = (centers[(i+1)%len(centers)]-src)%n or n
        powers = [t**multiplicities[(src+j)%n] for j in range(gap)]
        a, b = prod(1+w for w in powers), prod(1-w for w in powers)
        segments.append(((a+b)/2, (a-b)/2))
    table = {y: prod(s[y[i]^y[(i+1)%len(centers)]] for i, s in enumerate(segments))
             for y in product(range(2), repeat=len(centers))}
    total = sum(table.values())
    return {y: val/total for y, val in table.items()}


def compare_pins(target, starting_means, margin):
    n = len(starting_means)
    gap = 1
    tests = 0
    for i in range(n):
        others = [j for j in range(n) if i != j]
        for size in range(n):
            for pinned in combinations(others, size):
                for vals in product(range(2), repeat=size):
                    mass = [F(0), F(0)]
                    for word, prob in target.items():
                        if all(word[j] == val for j, val in zip(pinned, vals)):
                            mass[word[i]] += prob
                    for value in range(2):
                        excess = mass[value]/sum(mass)-starting_means[i]
                        assert excess >= margin
                        gap = min(gap, excess)
                        tests += 1
    return tests, gap


def cycle_check(multiplicities, colors, centers, sweeps, t, full):
    edges, nbr = cycle_fixture(multiplicities)
    schedule = layers(nbr, colors)
    cones = [update_cone(v, schedule, nbr, sweeps) for v in centers]
    assert all(a.isdisjoint(b) for a, b in combinations(cones, 2))
    for i, cone in enumerate(cones):
        assert all(v not in centers or v == centers[i] for _, v in cone)
    means = cycle_marginals(nbr, schedule, t, sweeps)
    target = cycle_stationary(multiplicities, centers, t)
    read = [means[i] for i in centers]
    q0 = {y: prod(mu if a else 1-mu for a, mu in zip(y, read)) for y in target}
    if full:
        weights = exact_sweeps(nbr, schedule, t, sweeps)
        assert joint(weights, centers) == q0
        assert all(joint(weights, [i])[1,] == mu for i, mu in enumerate(means))
        assert joint(equilibrium(len(nbr), edges, t), centers) == target
    p, kappa = comparison_constants(nbr, t)
    margin = p*kappa**(2*sweeps)
    assert margin >= p*kappa**(len(schedule)*sweeps)
    count, gap = compare_pins(target, read, margin)
    qfair = {y: (q0[y]+q0[tuple(1-a for a in y)])/2 for y in q0}
    moment = sum(target[y]**2/qfair[y] for y in target)
    assert moment > 1
    print(f"Cycle n={len(nbr)}, colors={len(schedule)}, sweeps={sweeps}, "
          f"center update cones {list(map(len, cones))}, {count} pinned checks, "
          f"min slack {float(gap):.9f} vs {float(margin):.9g}, projected C {float(moment):.9f}.")


def source_moments(n, edges, sweeps):
    # Exact homogeneous odds at lambda=1/3. The two-source target below has specified
    # equal component weights; it is an illustrative source law, prior to any physical lift.
    lam = F(1, 3)
    t = 2*lam/(1+lam*lam)
    nbr = adjacency(n, edges)
    coloring = greedy_colors(nbr, range(n))
    schedule = layers(nbr, [coloring[i] for i in range(n)])
    zero = exact_sweeps(nbr, schedule, t, sweeps)
    target = equilibrium(n, edges, t)
    z_p, z_q = sum(target), sum(zero)
    ones = (1 << n)-1
    h = sum(1 << i for i in range(n) if i%2)
    passive_bias = lam/(1+lam)
    active, with_passive, mixture = F(0), F(0), F(0)
    for x in range(1 << n):
        p = F(target[x], z_p)
        q = F(zero[x]+zero[x^ones], 2*z_q)
        raw_ones = (h^x).bit_count()
        passive = passive_bias**raw_ones*(1-passive_bias)**(n-raw_ones)
        qmixed = (q+passive)/2
        active += p*p/q
        with_passive += p*p/qmixed
        mixture += ((p+passive)/2)**2/qmixed
    assert active > 1 and with_passive > 1 and 1 < mixture <= (active+1)/2
    print(f"Full-source n={n}, sweeps={sweeps}, active vs fair Q {float(active):.10f}, "
          f"active vs mixed Q {float(with_passive):.10f}, source mixture vs mixed Q {float(mixture):.10f}.")


def sharp_edge(t):
    nbr = [[1], [0]]
    schedule = [(0,), (1,)]
    kappa = (1-t)/(1+t)
    eq = equilibrium(2, [(0, 1)], t)
    target = joint(eq, [0, 1])
    for s in range(1, 9):
        weights = exact_sweeps(nbr, schedule, t, s)
        for i in range(2):
            assert F(1, 2)-joint(weights, [i])[1,] == kappa**(2*s-1+i)/2
        q = joint(weights, [0, 1])
        assert all((q[a, b]+q[1-a, 1-b])/2 == target[a, b] for a, b in target)


def margulis_marginals():
    edges = mgg_edges(3)
    nbr = adjacency(9, edges)
    color = greedy_colors(nbr, range(9))
    schedule = layers(nbr, [color[i] for i in range(9)])
    t = F(1, 2)
    stationary = equilibrium(9, edges, t)
    one_step = exact_sweeps(nbr, schedule, t, 1, stationary)
    z, z_next = sum(stationary), sum(one_step)
    assert all(a*z == b*z_next for a, b in zip(one_step, stationary))
    p, kappa = comparison_constants(nbr, t)
    for s in (2, 3):
        zero = exact_sweeps(nbr, schedule, t, s)
        gaps = [F(1, 2)-joint(zero, [i])[1,] for i in range(9)]
        assert min(gaps) >= p*kappa**(2*s) > 0
        print(f"Margulis side 3, {s} sweeps, single-site deficits from "
              f"{float(min(gaps)):.9f} to {float(max(gaps)):.9f}.")


def midpoint_control():
    n, ell, t = 5, 2, F(4, 5)
    edges, nbr = cycle_fixture([1]*n)
    first = layers(nbr, (0, 1, 0, 1, 2))
    last = layers(nbr, (1, 0, 1, 2, 0))
    reverse = list(reversed(last))
    stationary = equilibrium(n, edges, t)
    norm = sum(stationary)
    pi = [F(a, norm) for a in stationary]
    theta = max(map(len, nbr))*(1-t)/(1+t)
    bound = 1-2*n*theta**ell
    assert 0 < bound < 1
    reverse_densities = []
    for y in range(1 << n):
        initial = [int(i == y) for i in range(1 << n)]
        back = exact_sweeps(nbr, reverse, t, ell, initial)
        z = sum(back)
        h = [F(w, z)/pi[i] for i, w in enumerate(back)]
        assert sum(pi[i]*abs(v-1) for i, v in enumerate(h))/2 <= n*theta**ell
        reverse_densities.append(h)
    minimum = None
    for x in range(1 << n):
        initial = [int(i == x) for i in range(1 << n)]
        mid = exact_sweeps(nbr, first, t, ell, initial)
        finish = exact_sweeps(nbr, last, t, ell, mid)
        z, z_end = sum(mid), sum(finish)
        f = [F(w, z)/pi[i] for i, w in enumerate(mid)]
        assert sum(pi[i]*abs(v-1) for i, v in enumerate(f))/2 <= n*theta**ell
        for y, h in enumerate(reverse_densities):
            overlap = sum(prob*a*b for prob, a, b in zip(pi, f, h))
            assert overlap == F(finish[y], z_end)/pi[y] and overlap >= bound
            minimum = overlap if minimum is None else min(minimum, overlap)
    print(f"High-temperature five-cycle, 1024 endpoint pairs, min midpoint overlap "
          f"{float(minimum):.9f} vs bound {bound}.")


if __name__ == "__main__":
    sharp_edge(F(2, 5))
    margulis_marginals()
    midpoint_control()
    # Full enumeration independently checks the cone predictions for every pin and center word.
    cycle_check([1, 2]*7, [i%2 for i in range(14)], [0, 7], 2, F(1, 2), True)
    # Three colors, irregular edge multiplicities and four non-equivalent centers.
    n = 90
    cycle_check(([1, 2, 1, 3, 2]*18), [i%3 for i in range(n)], [0, 22, 44, 67],
                3, F(2, 3), False)
    for repeats in (1, 2, 3):
        source_moments(4, mgg_edges(2), repeats)
        source_moments(7, cycle_fixture([1, 2, 1, 2, 1, 2, 1])[0], repeats)
