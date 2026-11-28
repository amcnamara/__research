"""Exact conditional-expectation shift construction and thermal law controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from thermal_cuts_on_regular_graphs_of_growing_girth import literal_graph
from regular_sector_spectral_sampler import loss


def tails(steps, rounds):
    # Count the suffixes violating the strict half-degree spectral test.
    return {s: sum(comb(steps, j) for j in range(steps+1) if 2*abs(s + steps - 2*j) > rounds)
            for s in range(-rounds, rounds+1)}


def bit_difference(q, j, prefix, sums, prior, bad, future):
    # E[bad | bit=0] minus E[bad | bit=1]. A character with a higher
    # nonzero bit still has fair current sign. Lower characters are fixed.
    value = 0
    for y in range(1 << j, 2 << j):
        s = sums[y]
        sign = 1 - 2*((prefix & y).bit_count() % 2)
        value += sign * (bad[s+1] - bad[s-1])
    mask = (2 << j) - 1
    collisions = sum((v & mask == prefix) - (v & mask == prefix + (1 << j)) for v in prior)
    remaining_bits = q - j - 1
    return (value << remaining_bits) + (collisions << future), (1 << (future+remaining_bits))


def fwht(data):
    a = list(data)
    width = 1
    while width < len(a):
        for start in range(0, len(a), 2*width):
            for j in range(start, start+width):
                x, y = a[j], a[j+width]
                a[j], a[j+width] = x+y, x-y
        width *= 2
    return a


def construct(q, rounds, forbidden):
    size = 1 << q
    prior = sorted(forbidden)
    assert len(prior) == len(set(prior))
    initial = (Q((size-1)*tails(rounds, rounds)[0], 1 << rounds)
               + Q(comb(rounds, 2) + rounds*len(prior), size))
    assert initial < 1
    sums = [0] * size
    chosen = []
    for step in range(rounds):
        future = rounds - 1 - step
        bad = tails(future, rounds)
        prefix = 0
        for j in range(q):
            delta, _ = bit_difference(q, j, prefix, sums, prior, bad, future)
            if delta > 0:
                prefix |= 1 << j
        chosen.append(prefix)
        prior.append(prefix)
        for y in range(size):
            sums[y] += 1 - 2*((y & prefix).bit_count() % 2)
    assert len(set(chosen)) == rounds and set(chosen).isdisjoint(forbidden)
    weights = [0] * size
    for z in chosen:
        weights[z] += 1
    spectrum = fwht(weights)
    assert spectrum == sums and spectrum[0] == rounds
    maximum = max(map(abs, spectrum[1:]))
    assert 2*maximum <= rounds
    return initial, maximum


def tiny_conditionals():
    q, t = 2, 3
    group = range(1 << q)
    old = {1}
    checks = 0

    def score(z):
        collisions = len([1 for a, b in combinations(z, 2) if a == b]) + sum(v in old for v in z)
        return collisions + sum(2*abs(sum((-1)**((v & y).bit_count() % 2) for v in z)) > t
                                for y in range(1, 1 << q))

    for step in range(t):
        future = t-step-1
        bad = tails(future, t)
        for z in product(group, repeat=step):
            sums = [sum((-1)**((v & y).bit_count() % 2) for v in z) for y in group]
            for j in range(q):
                for prefix in range(1 << j):
                    observed = []
                    for bit in (0, 1):
                        targets = [v for v in group if v % (2 << j) == prefix + (bit << j)]
                        values = [score(z + (v,) + end) for v in targets for end in product(group, repeat=future)]
                        observed.append(Q(sum(values), len(values)))
                    assert observed[0]-observed[1] == Q(*bit_difference(q, j, prefix, sums,
                                                                          [*old, *z], bad, future))
                    checks += 1
    return checks


def graph_stats(word, edges, n):
    uncut = [0] * n
    cuts = 0
    for a, b in edges:
        if (word >> a ^ word >> b) & 1:
            cuts += 1
        else:
            uncut[a] += 1
            uncut[b] += 1
    return cuts, uncut


def sync_word(s, ports):
    out = 0
    for i, sites in ports.items():
        bit = s >> (i-1) & 1
        for p, n in sites:
            out |= bit << p | (1-bit) << n
    return out


def heat_check(strength, rounds, direct_leaves):
    rows = [(1, -2, 3)]
    ports, base = literal_graph(rows, strength)
    edges = base * rounds
    degree = (strength + 2)*rounds
    native = {sync_word(s, ports): loss(s, rows) for s in range(8)}
    optimum = {x for x, v in native.items() if v == min(native.values())}
    assert len(optimum) == 6
    z = sync = opt = 0
    per_sector = Counter()
    weighted_wedge = Q(0)
    stats = {}
    for x in range(64):
        cut, uncut = graph_stats(x, edges, 6)
        mass = 1 << cut
        z += mass
        sync += mass * (x in native)
        opt += mass * (x in optimum)
        wedge = Q(sum(u*(u-1) for u in uncut), 6*degree*(degree-1))
        weighted_wedge += mass*wedge
        s = sum((sum((x >> p & 1) + 1 - (x >> n & 1) for p, n in sites) > len(sites)) << (i-1)
                for i, sites in ports.items())
        per_sector[s] += mass
        stats[x] = mass, wedge

    tv = 1 - Q(opt, z)
    one_minus_alpha = Q(1 << degree, 1 + (1 << degree))
    assert Q(sync, z) <= one_minus_alpha**(6-len(ports))
    data_tv = sum(abs(Q(mass, z) - (Q(1, len(optimum)) if x in optimum else 0))
                  for x, (mass, _) in stats.items()) / 2
    assert tv == data_tv and Q(sync-opt, opt) <= Q(1, 1 << (4*rounds-3))
    beta = Q(2*rounds*(rounds-1), 3*degree*(degree-1))
    beta_bad = Q(2*rounds*(2*rounds-1), degree*(degree-1))
    for x, v in native.items():
        assert stats[x][1] == beta + (beta_bad-beta)*v
    opt_wedge = sum(stats[x][1] for x in optimum)/len(optimum)
    assert abs(weighted_wedge/z-opt_wedge) <= 2*tv
    if strength >= 12:
        # Here W=12 and the one-site cloud has zero centered singular norm.
        b = rounds*(strength//4-2)
        moment = (1+Q(1, 1 << b))**6
        for s, total in per_sector.items():
            assert 1 <= Q(total, stats[sync_word(s, ports)][0]) <= moment
        assert Q(z-sync, sync) <= moment-1
        assert tv <= moment-1 + Q(1, 1 << (4*rounds-3))
        assert abs(weighted_wedge/z-beta) < (beta_bad-beta)/2
        odds = Q(1, 1 << b)
        optimum_weight = max(m for m, _ in stats.values())
        envelope = 2 * len(optimum) * optimum_weight * (1 + odds)**6
        published = Counter()
        rejected = 0
        for source in range(8):
            sync_source = sync_word(source, ports)
            source_prior = Q(1, 16) + (Q(1, 2 * len(optimum)) if sync_source in optimum else 0)
            for defects in range(64):
                x = defects ^ sync_source
                decoded = sum((sum((x >> p & 1) + 1 - (x >> n & 1) for p, n in sites) > len(sites))
                              << (i-1) for i, sites in ports.items())
                proposal = source_prior * odds**defects.bit_count() / (1+odds)**6
                if decoded != source:
                    rejected += 1
                    continue
                accept = Q(stats[x][0], 1) / (envelope * proposal)
                assert 0 <= accept <= 1
                published[x] += proposal * accept
        assert rejected and sum(published.values()) == z / envelope
        assert all(published[x]*envelope == mass for x, (mass, _) in stats.items())
        assert envelope/z <= 2*(1+odds)**6

    if direct_leaves:
        # Enumerate the actual joint distribution and the two incident private signs.
        full_tv = joint_wedge = Q(0)
        incident = [[i for i, edge in enumerate(edges) if v in edge] for v in range(6)]
        valid = 0
        for x, (mass, _) in stats.items():
            count = 0
            for leaves in range(1 << len(edges)):
                if any((x >> a & 1) == (x >> b & 1) == (leaves >> j & 1)
                       for j, (a, b) in enumerate(edges)):
                    continue
                count += 1
                alt = Q(1, mass*len(optimum)) if x in optimum else Q(0)
                full_tv += abs(Q(1, z) - alt)/2
                products = sum((-1)**((leaves >> a ^ leaves >> b) & 1)
                               for positions in incident for a, b in combinations(positions, 2))
                joint_wedge += Q(products, z*6*comb(degree, 2))
            assert count == mass
            valid += count
        assert valid == z and full_tv == data_tv and joint_wedge == weighted_wedge/z
    return tv


def frustrated_synchronized_wedges():
    rows = [(1, 2, 3), (-1, 2, 3), (1, -2, 3), (1, 2, -3), (-1, 2, 3)]
    strength, rounds = 10, 3
    ports, base = literal_graph(rows, strength)
    edges = base * rounds
    n = 6*len(rows)
    degree = (strength+2)*rounds
    beta = Q(2*rounds*(rounds-1), 3*degree*(degree-1))
    bad = Q(2*rounds*(2*rounds-1), degree*(degree-1))
    observed = []
    for s in range(8):
        cuts, uncut = graph_stats(sync_word(s, ports), edges, n)
        v = loss(s, rows)
        p = Q(sum(u*(u-1) for u in uncut), n*degree*(degree-1))
        assert p == beta + (bad-beta)*v/len(rows)
        observed.append((cuts, p, v))
    optimum = max(x for x, _, _ in observed)
    target_p = next(p for x, p, _ in observed if x == optimum)
    assert (target_p-beta)*len(rows)/(bad-beta) == min(v for _, _, v in observed) == 1


def main():
    count = tiny_conditionals()
    q, rounds = 15, 76
    expect, maximum = construct(q, rounds, set(range(4*rounds)))
    small = heat_check(1, 1, True)
    strong = heat_check(12, 20, False)
    frustrated_synchronized_wedges()
    print(f"Exact conditional increments checked={count}; cloud size={1<<q}, shifts={rounds}, "
          f"previous forbidden={4*rounds}, initial bad expectation={float(expect):.6f}, "
          f"maximum nontrivial character magnitude={maximum}")
    print(f"Six-site joint heat/optimal TV={small}; strengthened TV below 2^-70: {strong < Q(1, 1 << 70)}")
    assert strong < Q(1, 1 << 70)


if __name__ == "__main__":
    main()
