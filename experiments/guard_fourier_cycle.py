"""Check compressed source parity tests on raw character domains."""

from itertools import combinations, permutations
from math import cos, pi
from random import Random


def graph_stars(edges):
    vertices = range(1 + max(max(edge) for edge in edges))
    stars = [sum(1 << i for i, edge in enumerate(edges) if v in edge)
             for v in vertices]
    assert all(s.bit_count() == 3 for s in stars)
    return stars


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    yield 0


def sign(bits):
    return (-1) ** bits.bit_count()


def domain_edges(domain, stars):
    return [(s, s ^ star, v) for s in domain for v, star in enumerate(stars)
            if s < s ^ star and s ^ star in domain]


def print_controls(stars):
    p = len(stars)
    n = max(s.bit_length() for s in stars)
    realized = {sum(((edge_word & s).bit_count() % 2) << v
                    for v, s in enumerate(stars)) for edge_word in range(1 << n)}
    assert realized == {q for q in range(1 << p) if sign(q) == 1}
    scalar = {s for star in stars for s in subsets(star)}
    edges = domain_edges(scalar, stars)
    assert len(edges) == 4 * p
    for u, w, v in edges:
        assert u | w == stars[v]
        assert min(u.bit_count(), w.bit_count()) <= 1
    # Independent Fourier transform of all four local forbidden-row projectors.
    row_checks = 0
    for v, star in enumerate(stars):
        for charge in (1, -1):
            bad = [a for a in subsets(star) if sign(a) != charge]
            for u in scalar:
                for w in scalar:
                    weak = (sum(sign(a & (u ^ w)) for a in bad)
                            if (u | w) & ~star == 0 else 0)
                    strong = (sum(sign(a & (u ^ w)) for a in bad)
                              if (u ^ w) & ~star == 0 else 0)
                    assert weak == 4 * (int(u == w and (u & ~star) == 0)
                                        - charge * int((u ^ w) == star))
                    assert strong == 4 * (int(u == w) - charge * int((u ^ w) == star))
                    row_checks += 1
    # Relative gauges from the all-positive source, fixing each singleton.
    for q in range(1 << p):
        phases = dict.fromkeys(scalar, 1)
        for v, star in enumerate(stars):
            for s in subsets(star):
                if s.bit_count() >= 2:
                    phases[s] = sign(q & (1 << v))
        for u, w, v in edges:
            assert phases[u] * phases[w] == sign(q & (1 << v))
        assert all(phases[s] == 1 for s in scalar if s.bit_count() <= 1)
    return len(scalar), row_checks


def cycle_controls(stars, order):
    p = len(stars)
    domains = []
    s = 0
    for v in order:
        domains.append(s)
        s ^= stars[v]
    assert s == 0 and len(set(domains)) == p
    edges = domain_edges(set(domains), stars)
    assert len(edges) == p
    offsets = {s: i for i, s in enumerate(domains)}
    for u, w, v in edges:
        k = order.index(v)
        assert {offsets[u], offsets[w]} == {k, (k + 1) % p}
    return set(domains)


def signed_trace(domain, edges, minus_mask, length):
    neighbors = {s: [] for s in domain}
    for u, w, v in edges:
        phase = sign(minus_mask & (1 << v))
        neighbors[u].append((w, phase))
        neighbors[w].append((u, phase))
    trace = 0
    for root in domain:
        counts = {root: 1}
        for _ in range(length):
            updated = {}
            for u, weight in counts.items():
                for w, phase in neighbors[u]:
                    updated[w] = updated.get(w, 0) + weight * phase
            counts = updated
        trace += counts.get(root, 0)
    return trace


def gauge_obstruction(domain, edges):
    adjacency = {u: [] for u in domain}
    for u, w, v in edges:
        adjacency[u].append((w, v))
        adjacency[w].append((u, v))
    phase = {}
    for s in domain:
        if s in phase:
            continue
        phase[s] = 1
        pending = [s]
        while pending:
            u = pending.pop()
            for w, v in adjacency[u]:
                value = phase[u] * (-1 if v == 0 else 1)
                if w in phase:
                    if phase[w] != value:
                        return True
                else:
                    phase[w] = value
                    pending.append(w)
    return False


def main():
    graph_edges = [
        list(combinations(range(4), 2)),
        [(u, v) for u in range(3) for v in range(3, 6)],
        [(u, u ^ (1 << j)) for u in range(8) for j in range(3)
         if u < u ^ (1 << j)],
    ]
    rng = Random(4279)
    for graph in graph_edges:
        stars = graph_stars(graph)
        p = len(stars)
        dim, checked = print_controls(stars)
        orders = list(permutations(range(p))) if p <= 6 else [
            tuple(rng.sample(range(p), p)) for _ in range(80)]
        for order in orders:
            domain = cycle_controls(stars, order)
        edges = domain_edges(domain, stars)
        for k in range(1, p + 1):
            difference = signed_trace(domain, edges, 0, k) - signed_trace(domain, edges, 1, k)
            assert difference == (4 * p if k == p else 0)
        assert 1 - cos(pi / p) >= 2 / p**2
        # Adding modes can retain the obstruction. Removing any mode from
        # this minimum cycle loses it. Test arbitrary small domains too.
        for s in domain:
            subset = domain - {s}
            assert not gauge_obstruction(subset, domain_edges(subset, stars))
        candidates = range(1 << len(graph))
        for k in range(1, p):
            d = set(rng.sample(candidates, k))
            assert not gauge_obstruction(d, domain_edges(d, stars))
        for _ in range(10):
            d = domain.union(rng.sample(candidates, p))
            e = domain_edges(d, stars)
            assert gauge_obstruction(d, e)
            assert signed_trace(d, e, 0, p) > signed_trace(d, e, 1, p)
        print(f'{p} vertices, {dim} scalar modes, {checked} exact entries, '
              f'{1 << p} charge gauges, {len(orders)} prefix cycles')


if __name__ == '__main__':
    main()
