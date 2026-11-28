"""Inhomogeneous bond sums on one commuting square and its four stars."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from omitted_cycle_rank import components
from retuned_joined_cluster_bonds import horizontal
from sampler_local_views import mgg_edges


def squares(side):
    adj = [set() for _ in range(side**2)]
    edges = mgg_edges(side)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    regular = {v for v, row in enumerate(adj) if v % 64 and len(row) == 8
               and all(not row.intersection(adj[w]) for w in row)}
    count = 0
    example = None
    for u in regular:
        a, b = horizontal(u, side, 0), horizontal(u, side, 1)
        w = horizontal(a, side, 1)
        cycle = (u, a, w, b)
        if len(set(cycle)) != 4 or not set(cycle) <= regular:
            continue
        assert horizontal(b, side, 0) == w and w not in adj[u]
        count += 1
        if example is None:
            # Choose a small core for independent direct bond enumeration.
            pair_patches = [adj[x] | adj[y] for x, y in zip(cycle, cycle[1:] + cycle[:1])]
            augmented = {u, w} | adj[u]
            if (sum(x in augmented and y in augmented for x, y in edges) == 10 and
                    all(sum(v in patch and z in patch for v, z in edges) == 17 for patch in pair_patches)):
                example = cycle, adj, edges
    return count, example


def percolation_factor(vertices, edges, closed):
    """Average 2^(-number of clusters), summing each surviving core exactly."""
    remaining = set(vertices)
    factor = Fraction(1)
    edges = list(edges)
    while True:
        seen = {v: [] for v in remaining}
        for edge in edges:
            for v in edge[:2]:
                seen[v].append(edge)
        leaf = next((v for v, incident in seen.items() if len(incident) <= 1), None)
        if leaf is None:
            break
        remaining.remove(leaf)
        if seen[leaf]:
            edge = seen[leaf][0]
            factor *= 1 - closed[edge[2]] / 2
            edges.remove(edge)
        else:
            factor /= 2
    ids = {v: i for i, v in enumerate(sorted(remaining))}
    local = [(ids[u], ids[v]) for u, v, _ in edges]
    mass = 0
    for mask in range(1 << len(edges)):
        p = prod(1 - closed[e] if mask >> i & 1 else closed[e]
                 for i, (_, _, e) in enumerate(edges))
        mass += Fraction(p, 2**len(set(components(len(ids), local, mask))))
    return factor * mass


def flip_odds(flipped, vertices, edges, closed):
    inside = [(u, v, e) for e, (u, v) in enumerate(edges) if u in vertices and v in vertices]
    cut = [edge for edge in inside if (edge[0] in flipped) != (edge[1] in flipped)]
    agreed = [edge for edge in inside if edge not in cut]
    return (prod(closed[e] for _, _, e in cut) * percolation_factor(vertices, agreed, closed) /
            percolation_factor(vertices, inside, closed))


def check_vectors(example):
    cycle, adj, edges = example
    t = Fraction(1, 2**95)
    incident = [[e for e, pair in enumerate(edges) if v in pair] for v in cycle]
    square_edges = [next(e for e, p in enumerate(edges) if set(p) == {u, v})
                    for u, v in zip(cycle, cycle[1:] + cycle[:1])]
    rng = Random(630945)
    bank = []
    for common in (0, t/2, t, 2*t, Fraction(1, 4), 1):
        bank.append([Fraction(common)] * len(edges))
    for _ in range(8):
        bank.append([rng.choice((t/2, t, 2*t, Fraction(1, 2))) for _ in edges])
    # Keep all four star products exactly t^8 while forcing a large square
    # edge: this exercises a low pair probability as the only primary failure.
    compensating = [t] * len(edges)
    central = square_edges[0]
    compensating[central] = Fraction(1, 2)
    for i in (0, 1):
        other = next(e for e in incident[i] if e not in square_edges)
        compensating[other] = 2*t*t
    bank.append(compensating)
    modes = set()
    for z in bank:
        closed = [2*p/(1+p) for p in z]
        stars = [flip_odds({v}, {v} | adj[v], edges, closed) for v in cycle]
        assert stars == [prod(z[e] for e in local) for local in incident]
        pairs = []
        for i, (u, v) in enumerate(zip(cycle, cycle[1:] + cycle[:1])):
            pair = flip_odds({u, v}, adj[u] | adj[v], edges, closed)
            pairs.append(pair)
            assert pair * z[square_edges[i]]**2 <= 2**64 * stars[i] * stars[(i+1) % 4]
        u, _, opposite, _ = cycle
        augmented = flip_odds({u}, {u, opposite} | adj[u], edges, closed)
        square_probability = prod(1-z[e] for e in square_edges)
        # The selected augmented star has precisely the designated four-cycle.
        assert augmented * (1 - square_probability/2) == stars[0]
        if min(stars) < 5*t**8/7:
            modes.add("low star")
        elif max(stars) > 7*t**8/5:
            modes.add("high star")
        elif min(pairs) < t**14/2:
            modes.add("low pair")
        else:
            assert max(z[e] for e in square_edges) <= 2**34 * t
            assert augmented > 7*t**8/5
            modes.add("high augmented star")
    assert len(modes) == 4
    return len(bank)


def check_constants():
    t = Fraction(1, 2**95)
    g1 = Fraction(101, 100)**27 * Fraction(396, 379)
    g2 = Fraction(101, 100)**51 * Fraction(396, 364)
    assert 1 / (g1 + t**8) > Fraction(29, 40) and g1 < Fraction(11, 8)
    assert 1 / (g2 + t**14) > Fraction(27, 50)
    assert Fraction(7, 5) / (1 + Fraction(7, 5)*t**8) > Fraction(139, 100)
    assert 1 - 4 * 2**34 * t > Fraction(48, 49)
    for p, bound, q in ((Fraction(29, 40), Fraction(23, 32), Fraction(5, 7)),
                        (Fraction(11, 8), Fraction(69, 50), Fraction(139, 100)),
                        (Fraction(27, 50), Fraction(13, 25), Fraction(1, 2))):
        assert (p - bound)*(q - bound) < 0 and min(abs(p-bound), abs(q-bound)) >= Fraction(1, 512)


def check_unrestricted_mixture():
    # Every deterministic retained-bond set is an endpoint product law.
    edges = ((0, 1), (1, 2), (2, 3), (0, 3))
    t = Fraction(2, 5)
    law = [Fraction(0)] * 16
    for flags in product((False, True), repeat=len(edges)):
        mask = sum(1 << i for i, flag in enumerate(flags) if flag)
        clusters = len(set(components(4, edges, mask)))
        retained = sum(flags)
        weight = (1 - t)**retained * t**(len(edges) - retained) * 2**clusters
        for word in range(16):
            if all(not flag or not (((word >> u) ^ (word >> v)) & 1)
                   for flag, (u, v) in zip(flags, edges)):
                law[word] += weight / 2**clusters
    expected = [t**sum(((word >> u) ^ (word >> v)) & 1 for u, v in edges) for word in range(16)]
    assert law == expected


if __name__ == "__main__":
    counts = []
    witness = None
    for side in (16, 24, 32, 64, 128):
        count, patch = squares(side)
        counts.append(count)
        if witness is None and patch is not None:
            witness = patch
    assert witness is not None and counts[-1] > 128**2 // 2
    print(f"Checked {sum(counts):,} four-corner patches at five torus sizes: {counts}.")
    cases = check_vectors(witness)
    check_constants()
    check_unrestricted_mixture()
    print(f"Checked {9*cases} inhomogeneous patch odds, all four failures, physical margins and 16 FK atoms.")
