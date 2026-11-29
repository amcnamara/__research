"""Separate canonical right masks on shared clause scopes of the actual folded test."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms


def folded_support():
    atoms = list(actual_atoms())
    reports = []
    for prefix in (0, 1, 2, 3):
        groups = defaultdict(lambda: defaultdict(Counter))
        for m, v, side, a, b, phase, mass in atoms:
            groups[(m, v, side)[:prefix]][tuple(sorted((a, b)))][phase] += mass
        names = edges = unit_checks = 0
        for positive in groups.values():
            neighbors = defaultdict(set)
            pure = set()
            for (a, b), weights in positive.items():
                neighbors[a].add(b)
                neighbors[b].add(a)
                assert weights[0] != weights[1]
                if ((a-1) ^ (b-1)).bit_count() == 1:
                    assert set(weights) == {1}
                    pure.update((a, b))
                    unit_checks += 1
            assert pure == set(neighbors)
            assert len({frozenset(n) for n in neighbors.values()}) == len(neighbors)
            names += len(neighbors)
            edges += len(positive)
        reports.append((len(groups), names, edges, unit_checks))
    assert len(atoms) == 21120 and reports[0][:3] == (1, 124, 3890)
    return len(atoms), reports


def rectangles(local_masks):
    """Each word indexes one of the complete 8^u right inputs."""
    u = len(local_masks)
    all_sites = 8**u
    slices = []
    for j, masks in enumerate(local_masks):
        digits = [sum(1 << i for i in range(all_sites) if i // 8**j % 8 == v) for v in range(8)]
        slices.append([sum(digits[v] for v in range(8) if mask >> v & 1) for mask in masks])
    cells = [(1 << all_sites)-1]
    for choices in slices:
        cells = [old & new for old in cells for new in choices]
    return cells


def canonical_domain(domain):
    return domain ^ (1 << (domain.bit_length()-1))


def four_copy_controls():
    u = 4
    domains = rectangles([[255 ^ (1 << i) for i in range(8)]]*u)
    domain = domains[1234]
    canonical = canonical_domain(domain)
    others = [canonical_domain(d) for d in domains if d != domain]
    assert min((domain & ~d).bit_count() for d in domains if d != domain) == 7**(u-1)
    fibers = rectangles([[sum(1 << v for v in range(8) if v >> j & 1 == bit)
                          for j, bit in product(range(3), range(2))]]*u)
    fibers = [f & domain for f in fibers]
    assert (len(fibers), min(f.bit_count() for f in fibers), max(f.bit_count() for f in fibers)) == (1296, 81, 256)
    gaps = [(a & ~b).bit_count() for a in fibers for b in fibers if a != b]
    assert min(gaps) >= 3**(u-1) and len(gaps) == 1296*1295
    rng = Random(194061)
    witnesses = 0
    only_first = 0
    for i in range(150):
        x = rng.getrandbits(8**u) & canonical
        second_domain = canonical if i % 2 == 0 else others[rng.randrange(len(others))]
        xp = rng.getrandbits(8**u) & second_domain
        assert x != xp
        if xp & ~canonical:
            fiber = rng.choice(fibers)
            only_first += 1
        else:
            fiber = next(f for f in fibers if (x ^ xp) & f not in (0, f))
        y = (x & fiber) | (rng.getrandbits(8**u) & canonical & ~fiber)
        assert y != x and y != xp and (x ^ y) & fiber == 0
        assert all(y & ~other for other in others)
        assert xp & ~canonical or all((xp ^ y) & f not in (0, f) for f in fibers)
        witnesses += 1
    # A forced projection slice never fits in a singleton difference, over any domain.
    assert min(f.bit_count() for f in fibers) > 1
    return len(domains), len(gaps), min(gaps), witnesses, only_first


def consecutive_omissions():
    graph = defaultdict(set)
    counts = Counter()
    for omitted in range(31):
        retained = [v for v in range(31) if v != omitted]
        for a, b in zip(retained[::2], retained[1::2]):
            graph[a].add(b)
            graph[b].add(a)
            counts[a, b] += 1
    edges = {(j, j+1) for j in range(30)} | {(j, j+2) for j in range(0, 29, 2)}
    assert set(counts) == edges
    assert all(graph[a] != graph[b] for a, b in combinations(graph, 2))
    return len(counts), sum(counts.values())


if __name__ == "__main__":
    print("Genuine folded signed supports by pooled, face, query and bank", folded_support())
    print("Shared four-copy domains, separated projections and explicit neighbors", four_copy_controls())
    print("Distinct connector edges and omitted-shore occurrences", consecutive_omissions())
