"""Exact FK controls and compressed examples for the Shannon/KL bond bound."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import prod

from omitted_cycle_rank import components, disagreements, second_moment


def reduced_log(x):
    """Rational bounds for log(x), 1 <= x <= 2, from the atanh series."""
    z = (x - 1) / (x + 1)
    term = z
    lower = F(0)
    for j in range(16):
        lower += 2 * term / (2*j + 1)
        term *= z*z
    upper = lower + 2 * term / (33 * (1 - z*z))
    return lower, upper


LOG_TWO = reduced_log(F(2))


@lru_cache(maxsize=None)
def log_bounds(x):
    x = F(x)
    if x <= 0:
        raise ValueError("log needs positive mass")
    power = x.numerator.bit_length() - x.denominator.bit_length()
    mantissa = x / F(2)**power
    if mantissa < 1:
        power -= 1
        mantissa *= 2
    lo, hi = reduced_log(mantissa)
    a, b = LOG_TWO
    lo += min(power*a, power*b)
    hi += max(power*a, power*b)
    # Outward rounding keeps sums of unrelated logarithms on one rational grid.
    scale = 1 << 64
    return F((lo * scale).__floor__(), scale), F((hi * scale).__ceil__(), scale)


def information(terms):
    """Enclose sum mass*log(ratio), grouping equal ratios before evaluation."""
    masses = Counter()
    for mass, ratio in terms:
        if mass:
            masses[ratio] += mass
    lower = upper = F(0)
    for ratio, mass in masses.items():
        lo, hi = log_bounds(ratio)
        lower += mass * lo
        upper += mass * hi
    return lower, upper


def divergence(p, q):
    return information((a, a/b) for a, b in zip(p, q) if a)


def entropy(p):
    return information((a, 1/a) for a in p if a)


def bond_product(marginals):
    return [prod((p if mask >> i & 1 else 1-p for i, p in enumerate(marginals)),
                 start=F(1)) for mask in range(1 << len(marginals))]


def marginals(law, m):
    return [sum(p for mask, p in enumerate(law) if mask >> i & 1) for i in range(m)]


def spin_projection(law, cuts, counts):
    return [sum(p / (1 << count) for mask, (p, count) in enumerate(zip(law, counts))
                if not mask & cut) for cut in cuts]


def check_fk_graph(n, edges, t):
    """Compare both implementations of a diluted FK word and their bit costs."""
    m = len(edges)
    counts = [len(set(components(n, edges, mask))) for mask in range(1 << m)]
    base = bond_product([1-v for v in t])
    fk_weights = [p * (1 << count) for p, count in zip(base, counts)]
    z = sum(fk_weights)
    fk = [w/z for w in fk_weights]
    uniform = [F(1, 1 << m)] * (1 << m)
    cuts = [disagreements(edges, word) for word in range(1 << n)]
    weights = [prod((v for i, v in enumerate(t) if cut >> i & 1), start=F(1))
               for cut in cuts]
    target = [w/sum(weights) for w in weights]
    assert spin_projection(fk, cuts, counts) == target
    assert bond_product([F(1, 2)] * m) == uniform
    for mask in range(1 << m):
        forced = bond_product([F((mask >> i) & 1) for i in range(m)])
        assert forced[mask] == sum(forced) == 1

    for theta in (F(1), F(1, 2), F(1, 8), F(1, 64)):
        nu = [(1-theta)*u + theta*f for u, f in zip(uniform, fk)]
        assert sum(nu) == 1
        q = spin_projection(nu, cuts, counts)
        assert sum(q) == 1 and all(a >= theta*b for a, b in zip(q, target))
        assert 1 <= second_moment(target, q) <= 1/theta

        # One correlated bond draw, with the product of its own marginals as reference.
        local = marginals(nu, m)
        product_reference = bond_product(local)
        tc = divergence(nu, product_reference)
        fair_kl = divergence(nu, uniform)
        fk_kl = divergence(fk, uniform)
        if product_reference != uniform:
            assert tc[1] <= fair_kl[0]
        else:
            assert tc == fair_kl
        gap = [divergence((p, 1-p), (F(1, 2), F(1, 2))) for p in local]
        assert tc[0] + sum(x[0] for x in gap) <= fair_kl[1]
        assert fair_kl[0] <= tc[1] + sum(x[1] for x in gap)
        if theta < 1 and fk != uniform:
            assert fair_kl[1] <= theta*fk_kl[0]
        else:
            assert fair_kl == (theta*fk_kl[0], theta*fk_kl[1])
        assert fk_kl[1] <= m * LOG_TWO[0]

        # A rare label reveals the full FK mask. Each label conditionally has product bonds.
        labels = [1-theta, *(theta*f for f in fk)]
        assert [labels[0]*u + w for u, w in zip(uniform, labels[1:])] == nu
        h = entropy(labels)
        binary = entropy((theta, 1-theta))
        fk_entropy = entropy(fk)
        assert binary[0] + theta*fk_entropy[0] <= h[1]
        assert h[0] <= binary[1] + theta*fk_entropy[1]
        assert h[1] <= binary[0] + theta*m*LOG_TWO[0]


def separated_controls(bits, theta):
    """Two synthetic finite alphabets, compressed by exact symmetry of their atoms."""
    size = 1 << bits
    epsilon = F(1, size)
    lo_l, hi_l = log_bounds(F(size))
    assert lo_l >= 16

    # One heavy seed. E is the two constant words among the 2^(bits+1) bond words.
    # Forced fair constants preserve every fair marginal, so TC is binary KL exactly.
    alpha = F(3, 4)
    conditional_hit = theta + (1-theta)*epsilon
    hit = alpha*conditional_hit + (1-alpha)*epsilon  # includes the uninformed passive draw
    budget = 1/hit  # target uniform on the two constant words
    assert budget**4 <= size
    assert hit >= 1/(8*budget)
    actual_kl = divergence((conditional_hit, 1-conditional_hit), (epsilon, 1-epsilon))
    event_kl = divergence((hit, 1-hit), (epsilon, 1-epsilon))
    assert alpha * actual_kl[0] >= event_kl[1]
    assert event_kl[0] >= hit*(log_bounds(hit/epsilon)[1]-1)
    assert hit*(log_bounds(hit/epsilon)[0]-1) >= hi_l/(16*budget)

    # Many light deterministic seeds, each separated by the complement of its own atom.
    # The target is uniform on 'size' words. One seed has additional mass 1-theta.
    heavy = 1-theta+theta/size
    light = theta/size
    tail = (size-1)*light
    assert heavy**2 >= epsilon > light**2
    assert heavy + tail == 1 and F(size-1, size) >= 1-2*F(1, 1 << (bits//2))
    budget = epsilon**2/heavy + (size-1)*epsilon**2/light
    assert budget**4 <= size and tail >= 1/(8*budget)
    h = information([(heavy, 1/heavy), (tail, 1/light)])
    assert h[0] >= hi_l/(16*budget)
    assert tail * log_bounds(1/light)[0] >= tail*hi_l/2


def main():
    graphs = [
        (3, [(0, 1), (1, 2), (2, 0)]),
        (4, [(0, 1), (0, 1), (1, 2), (2, 2)]),
        (5, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4)]),
    ]
    bond_atoms = spin_atoms = 0
    for n, edges in graphs:
        for t in ([F(1, 3)] * len(edges),
                  [F(i % 4 + 1, i % 4 + 4) for i in range(len(edges))]):
            check_fk_graph(n, edges, t)
            bond_atoms += 4 * (1 << len(edges))
            spin_atoms += 4 * (1 << n)
    print(f"24 rational FK mixtures: {bond_atoms} bond atoms and {spin_atoms} spin atoms.")
    for bits in (32, 40):
        for theta in (F(1, 8), F(1, 32), F(1, 64)):
            separated_controls(bits, theta)
    print("12 compressed separated-event controls across the entropy and total-correlation branches.")


if __name__ == "__main__":
    main()
