"""Exact separator laws, bridge-chain moments and a local selector control."""

from fractions import Fraction
from itertools import product
from math import prod

from regional_dynamics_barrier import cut
from sampler_local_views import gate_weight


EDGES = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3))


def bit(word, site):
    return (word >> site) & 1


def relative_tables(t, shared_odds):
    tables = []
    for word in range(16):
        shared = bit(word, 0) ^ bit(word, 1)
        wing_normalizer = 2 * t if shared else 1 + t*t
        wing_weights = [t**((bit(word, 0) ^ bit(word, j)) + (bit(word, 1) ^ bit(word, j)))
                        for j in (2, 3)]
        tables.append(shared_odds**shared / (1 + shared_odds) *
                      prod(wing_weights) / wing_normalizer**2)
    # Each law is conditional on the spin at site 0.
    assert sum(tables[::2]) == sum(tables[1::2]) == 1
    return tables


def check_chain(k, attachments, t):
    r = 2*t / (1 + t*t)
    actual, isolated = t*r*r, t*r
    correct = relative_tables(t, actual)
    proposal = relative_tables(t, isolated)
    edges = [(4*j + u, 4*j + v) for j in range(k) for u, v in EDGES]
    bridges = [(4*j + u, 4*(j+1) + v) for j, (u, v) in enumerate(attachments)]
    graph = edges + bridges
    weights = [t**cut(word, graph) for word in range(1 << (4*k))]
    partition = sum(weights)
    qsum = moment = 0
    for word, weight in enumerate(weights):
        factors = [word >> (4*j) & 15 for j in range(k)]
        scale = t**cut(word, bridges) / (2 * (1 + t)**len(bridges))
        p = weight / partition
        q = scale * prod(proposal[z] for z in factors)
        assert p == scale * prod(correct[z] for z in factors)
        qsum += q
        moment += p*p / q
    exact = 1 + t*r*(1-r)**2 / (1 + t*r*r)**2
    assert qsum == 1 and moment == exact**k
    return len(weights)


def check_local_physical_control():
    # Thirteen cycle selectors allocate three pins and ten actual clause gates.
    # Integrate every gate and reward, keeping the first gate in a bounded
    # joint multiplier. The zero-temperature and thermodynamic limits are unused.
    size, scale, strength = 13, 64, 24
    penalty = Fraction(1, scale)
    t = 2*penalty / (1 + penalty*penalty)
    r = 2*t / (1 + t*t)
    actual = t*r*r
    full = (1 << size) - 1
    factors = {(s, u, v): int(scale**2 * gate_weight(s, u, v, penalty))
               for s, u, v in product(range(2), repeat=3)}
    selectors = []
    for mask in range(1 << size):
        if mask.bit_count() <= size//2:
            continue
        walls = (mask ^ ((mask >> 1) | ((mask & 1) << (size - 1)))).bit_count()
        active = mask.bit_count()
        rewards = (2 * scale)**active * (1 + scale)**(size - active)
        selectors.append((mask, rewards * scale**(strength * (size - walls))))
    masses = []
    for word in range(16):
        clauses = []
        for i, j in EDGES:
            a, b = bit(word, i), bit(word, j)
            clauses.extend(((1 - a, b), (a, 1 - b)))
        total = good = 0
        for mask, weight in selectors:
            failures = sum(bit(word, i + 1) * (1 - bit(mask, i)) for i in range(3))
            value = weight * scale**(3 - failures)
            u, v = clauses[0]
            selector = bit(mask, 3)
            first = sum(scale**(2 - (gate != (selector and not u)) - (gate and not v)) *
                        (256 + ((word + mask + 3*gate) % 5)) for gate in (0, 1))
            value *= first * prod(factors[bit(mask, 3 + j), u, v]
                                  for j, (u, v) in enumerate(clauses[1:], start=1))
            total += value
            if mask == full:
                good = value
        assert 396 * (total - good) <= 13 * total
        masses.append(total)
    for anchor in (0, 1):
        agree = sum(mass for word, mass in enumerate(masses)
                    if bit(word, 0) == bit(word, 1) == anchor)
        disagree = sum(mass for word, mass in enumerate(masses)
                       if bit(word, 0) == anchor and bit(word, 1) != anchor)
        assert actual * agree <= 2 * disagree <= 4 * actual * agree
    return len(selectors) * len(masses)


def check_prefix_bound():
    paths = 0
    for t in (Fraction(1, 32), Fraction(1, 8)):
        r = 2*t / (1 + t*t)
        upper = 2*t*r*r / (1 + 2*t*r*r)
        lower = t*r / (1 + t*r)
        passive = t / (1 + t)
        assert upper < lower <= passive
        base = 1 + (lower - upper)**2 / (lower * (1 - lower))
        for k in (1, 3, 7):
            moment = sharp = 0
            for word in range(1 << k):
                p = q = independent_p = independent_q = Fraction(1)
                ones = 0
                for i in range(k):
                    a = upper * Fraction(ones + 1, i + 1)
                    b = lower + (passive - lower) * Fraction(ones, i + 1)
                    if bit(word, i):
                        p *= a
                        q *= b
                        independent_p *= upper
                        independent_q *= lower
                        ones += 1
                    else:
                        p *= 1 - a
                        q *= 1 - b
                        independent_p *= 1 - upper
                        independent_q *= 1 - lower
                moment += p*p / q
                sharp += independent_p**2 / independent_q
                paths += 1
            assert moment >= base**k and sharp == base**k
    return paths


if __name__ == "__main__":
    words = 0
    for t in (Fraction(1, 8), Fraction(2, 5), Fraction(3, 4)):
        for links in ((), ((0, 0),), ((3, 1),), ((0, 0), (0, 0)), ((3, 2), (1, 3))):
            words += check_chain(len(links) + 1, links, t)
    r = Fraction(20, 29)
    t = Fraction(2, 5)
    assert t*r == Fraction(8, 29) and t*r*r == Fraction(160, 841)
    assert 1 + t*r*(1-r)**2/(1+t*r*r)**2 == Fraction(1020793, 1002001)
    assert Fraction(101, 100)**18 * Fraction(396, 383) < 2
    print(f"Checked {words:,} bridge-chain word probabilities and 15 exact active moments.")
    print(f"Checked {check_local_physical_control():,} selector/source terms, all 16 pin bounds and both separator odds.")
    print(f"Checked the sharp Bernoulli product bound and {check_prefix_bound()} adaptive discrepancy paths.")
