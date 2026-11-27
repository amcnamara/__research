"""Exact controls for reciprocal activities, boundary gluing, and surface signs."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random


def boundary_table(edges):
    table = {0: Fraction(1)}
    for sites, weight in edges:
        extended = defaultdict(Fraction, table)
        for boundary, value in table.items():
            extended[boundary ^ sites] += value * weight
        table = extended
    return table


def spanning_representatives(edges):
    representatives = {0: ()}
    for index, (sites, _) in enumerate(edges):
        if sites in representatives:
            continue
        extra = {boundary ^ sites: indices + (index,)
                 for boundary, indices in representatives.items()}
        representatives.update(extra)
    return representatives


def physical_moment(edges, n, boundary):
    numerator = denominator = Fraction(0)
    for word in range(1 << n):
        weight = Fraction(1)
        for sites, activity in edges:
            weight *= 1 + (-1)**((word & sites).bit_count() % 2) * activity
        numerator += weight * (-1)**((word & boundary).bit_count() % 2)
        denominator += weight
    return numerator / denominator


def glued_entry(edges, root_boundary):
    def visit(indices):
        inside = [edges[i] for i in indices]
        outside = [e for i, e in enumerate(edges) if i not in indices]
        allowed = set(spanning_representatives(inside)).intersection(
            b ^ root_boundary for b in spanning_representatives(outside))
        if len(indices) <= 2:
            local = boundary_table(inside)
            return {d: local[d] for d in allowed}
        midpoint = len(indices) // 2
        left = visit(indices[:midpoint])
        right = visit(indices[midpoint:])
        return {d: sum(v * right.get(d ^ b, 0) for b, v in left.items())
                for d in allowed}
    return visit(list(range(len(edges)))).get(root_boundary, 0)


def check_graphs():
    rng = Random(442)
    moments = path_checks = 0
    for size in range(3, 8):
        pairs = list(combinations(range(size), 2))
        for fixture in range(4):
            eligible = pairs if fixture < 3 else [p for p in pairs if p[1] != size - 1]
            selected = rng.sample(eligible, min(len(eligible), size + 2))
            edges = [((1 << i) | (1 << j), rng.choice((Fraction(-1, 3),
                     Fraction(2, 5), Fraction(-3, 7)))) for i, j in selected]
            table = boundary_table(edges)
            paths = spanning_representatives(edges)
            for boundary in range(1 << size):
                if boundary.bit_count() % 2:
                    continue
                value = table.get(boundary, 0)
                assert glued_entry(edges, boundary) == value
                assert value / table[0] == physical_moment(edges, size, boundary)
                moments += 1
                if boundary in paths:
                    path = set(paths[boundary])
                    conductances = []
                    factor = Fraction(1)
                    for i, (sites, x) in enumerate(edges):
                        if i in path:
                            factor *= x
                            x = 1 / x
                        conductances.append((sites, x))
                    assert factor * boundary_table(conductances)[0] == value
                    path_checks += 1
    return moments, path_checks


def check_walsh():
    signs_checked = 0
    for genus in range(1, 4):
        # Extra cycle coordinates in the kernel of the homology map.
        homology_count = 1 << (2 * genus)
        total = 2 * homology_count
        even_positions = sum(1 << (2 * i) for i in range(genus))
        for offset in (0, 1, total - 1):
            signs = [(-1)**(((z ^ offset) & ((z ^ offset) >> 1) &
                            even_positions).bit_count() % 2) for z in range(total)]
            spectrum = [Fraction(sum(s * (-1)**((z & a).bit_count() % 2)
                                     for z, s in enumerate(signs)), total)
                        for a in range(total)]
            assert all(v*v == Fraction(1, homology_count)
                       for v in spectrum[:homology_count])
            assert not any(spectrum[homology_count:])
            for k in (0, 1, homology_count // 2, homology_count):
                error = Fraction(0)
                for z, sign in enumerate(signs):
                    projected = sum(v * (-1)**((z & a).bit_count() % 2)
                                    for a, v in enumerate(spectrum[:k]))
                    error += (sign - projected)**2 / total
                assert error == 1 - Fraction(k, homology_count)
                signs_checked += 1
    return signs_checked


def check_euler():
    # Three layers of the addition table have no repeated pairs of sites.
    order = 29
    sites, clauses = 3 * order, order**2
    assert sites <= clauses // 8
    triples = [(i, order+j, 2*order+(i+j) % order)
               for i in range(order) for j in range(order)]
    rng = Random(714)
    checks = 0
    for _ in range(3):
        rng.shuffle(triples)
        for t in (clauses // 2 + 1, 3 * clauses // 4, clauses - 1):
            pairs = [p for triple in triples[:t] for p in combinations(triple, 2)]
            assert len(set(pairs)) == len(pairs) == 3*t
            # Give each pair a private series path of two edges. Double deletions
            # on one path cannot destroy two minor edges.
            for deleted in (0, t//3, t):
                lost = {e//2 for e in rng.sample(range(2 * len(pairs)), deleted)}
                remaining = len(pairs) - len(lost)
                assert remaining - 3*sites >= 3*t - deleted - 3*sites > 0
                checks += 1
    return checks


if __name__ == '__main__':
    moments, reciprocals = check_graphs()
    print(f'{moments} exact spin/gluing moments, {reciprocals} reciprocal identities, '
          f'{check_walsh()} sharp Walsh errors, {check_euler()} robust Euler excesses.')
