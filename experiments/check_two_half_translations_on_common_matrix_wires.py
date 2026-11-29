"""A legal third-wire routing with isomorphic single-wire observations at both addresses."""

from collections import defaultdict
from itertools import product
from random import Random

from check_companion_width_on_one_four_corner_matrix import actual_template
from check_third_shore_marks_on_the_common_matrix import marks_at
from companion_width_on_one_four_corner_matrix import CompanionLayout
from counting_rounds_on_doubled_four_corner_prints import layer_edges
from sampler_local_views import mgg_edges
from third_shore_marks_on_the_common_matrix import MARKS


def translate(v, side, dx, dy):
    x, y = divmod(v, side)
    return ((x+dx*side//2) % side)*side+(y+dy*side//2) % side


def edge_orbit(u, v, side):
    return {tuple(sorted((translate(u, side, dx, dy), translate(v, side, dx, dy))))
            for dx, dy in product((0, 1), repeat=2)}


def symmetric_third_links(side):
    if side < 2 or side % 2:
        raise ValueError("the two half translations require positive even side")
    edges = {tuple(sorted(edge)) for edge in mgg_edges(side)}
    used = [0]*side**2
    for u, v in sorted(edges):
        orbit = edge_orbit(u, v, side)
        if (u, v) != min(orbit):
            continue
        assert orbit <= edges
        assert len({w for pair in orbit for w in pair}) == 2*len(orbit)
        color = next(c for c in range(15) if not ((used[u] | used[v]) >> c & 1))
        for a, b in sorted(orbit):
            used[a] |= 1 << color
            used[b] |= 1 << color
            yield a, b, color


def compare_wires():
    results = []
    roles = [[r[:3] for r in actual_template(charge) if r[3] == 5] for charge in (0, 1)]
    for side in (12, 384):
        links = list(symmetric_third_links(side))
        table = {(a, b): c for a, b, c in links}
        assert len(table) == len(links)
        for (a, b), color in table.items():
            assert all(table[e] == color for e in edge_orbit(a, b, side))
        tags = marks_at(side, lambda q: links)
        half = side**2//2
        hit = [sum(tag in MARKS for tag in tags[first:first+half]) for first in (0, half)]
        assert hit[0] == hit[1]
        for site in range(side**2):
            other = translate(site, side, 1, 0)
            assert tags[site] == tags[other]
            for v in (0, 1):
                charge = int(site >= half) ^ v
                other_charge = int(other >= half) ^ (1 ^ v)
                assert charge == other_charge and roles[charge][site % 6] == roles[other_charge][other % 6]
        results.append((side, len(links), side**2, hit))
    return results


def ordinary_costs():
    layout = CompanionLayout(1, 1)
    edges = layer_edges(layout.width, layout.degree, Random(8713))
    checked = 0
    for rhs in ([0]*18, [i % 2 for i in range(18)]):
        old = layout.clauses(edges, rhs)
        by_row = defaultdict(list)
        for p, (e, _, _, _) in enumerate(layout.packets()):
            by_row[e].extend(old[4*p:4*p+4])
        for e, clauses in by_row.items():
            a, b, c = layout.names(edges[e], e, (0, 0, 0))
            for a0, a1, b0, b1, third in product((0, 1), repeat=5):
                word = {a:a0, a+1:a1, b:b0, b+1:b1, c:third, c+1:third}
                assert sum(not any(word[abs(l)] ^ (l < 0) for l in cl) for cl in clauses) == 4
                checked += len(clauses)
    return checked


if __name__ == '__main__':
    print('Both seam translations (side, colored edges, attributed hubs, marks by half):',
          compare_wires(), flush=True)
    print('Literal ordinary evaluations after equal third pins:', ordinary_costs())
