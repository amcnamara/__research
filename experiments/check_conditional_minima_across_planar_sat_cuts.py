"""Independent parity-resolved interior enumeration and a forced hot diamond in a growing grid."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_cyclic_interfaces_on_the_original_planar_sat_source import grid_cycle
from check_joined_planar_sat_boundary_multiplicities import (
    independent_old_prices, joined_diamonds, joined_triangles, make_law, partial_field,
)
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from conditioned_cyclic_planar_sat_spin_words import (
    MeasuredSpinMinima, assignment_syndrome, union_coefficients,
)
from joining_cyclic_planar_sat_piece_interfaces import CyclicSpinLaw
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms
from readout_frontier import basis_insert


def direct(law, checks):
    """Use explicit old words and local parity histograms in the original coordinates."""
    def signature(word):
        return sum(((word & row).bit_count() % 2) << i for i, row in enumerate(checks))
    tables = []
    for j in range(len(law.ends)):
        start = law.n + 12*j
        signs = [signature(x << start) for x in range(4096)]
        cases = []
        for a, b in product((0, 1), repeat=2):
            counts = Counter(zip(signs, local_prices((law.field >> start) & 4095, a, b), strict=True))
            costs = {}
            for (s,e), ways in sorted(counts.items()):
                costs.setdefault(s, (e,ways))
            cases.append(costs)
        tables.append(cases)
    expected = {}
    for x in range(1 << law.n):
        cost = -x.bit_count()-4*(x & law.field).bit_count()
        running = {signature(x): (cost, 1)}
        for (u, v), cases in zip(law.ends, tables, strict=True):
            edge = cases[2*((x >> u) & 1) + ((x >> v) & 1)]
            fresh = {}
            for i, (e, count) in running.items():
                for j, (p, mult) in edge.items():
                    new = e + p
                    if i^j not in fresh or new < fresh[i^j][0]:
                        fresh[i^j] = new, count*mult
                    elif new == fresh[i^j][0]:
                        fresh[i^j] = new, fresh[i^j][1] + count*mult
            running = fresh
        for i, (energy, count) in running.items():
            if i not in expected or energy < expected[i][0]:
                expected[i] = energy, count
            elif energy == expected[i][0]:
                expected[i] = energy, expected[i][1]+count
    return expected


def small():
    samples = 0
    for graph, old_only in [(joined_diamonds(3), True),
                            (nx.MultiGraph([(0, 1)]*3), False), (joined_triangles(2), False)]:
        rng = Random(74031 + len(graph))
        field = partial_field(graph, set(range(4)), seam=37) if old_only else rng.getrandbits(19*len(graph))
        law = make_law(CyclicSpinLaw, graph, field, Fraction(1, 2))
        checks = (3,) if old_only else tuple(rng.getrandbits(law.N) for _ in range(3))
        columns = [sum(((row >> i) & 1) << j for j, row in enumerate(checks)) for i in range(law.N)]
        model = MeasuredSpinMinima(law, columns, len(checks))
        exact = direct(law, checks)
        assert exact == model.measure()
        if not old_only:
            levels, _ = sector_histograms(law, columns, len(checks))
            for syndrome, hist in enumerate(levels):
                assert (min(hist),hist[min(hist)]) == exact[syndrome]
                assert sum(hist.values()) == 1 << (law.N-len(checks))
        if old_only:
            assert exact == {0: (-241,105378373008), 1: (-240,2221210803600)}
            prices = independent_old_prices(law)
            for length in (1,3,6):
                mask = (1 << length)-1
                for value in range(1 << length):
                    subgroup = model.measure(mask,value)
                    for s, (floor, _) in exact.items():
                        actual = sum(n for x,(e,n) in enumerate(prices)
                                     if (x&mask) == value and ((x&3).bit_count()&1) == s and e == floor)
                        candidate = subgroup.get(s)
                        assert actual == (candidate[1] if candidate and candidate[0] == floor else 0)
        for s,(floor,count) in exact.items():
            for _ in range(3):
                word = model.ground_word(s, floor, count, rng)
                assert law.energy(word) == floor and assignment_syndrome(columns, word) == s
                samples += 1
        print("old vertices, raw edge copies, rank, exact ground sectors", law.n, len(law.ends), len(checks),
              sorted(exact.items()), flush=True)

    # Check overlapping charts and their integer inclusion-exclusion coefficients independently.
    groups = (((0,1),(2,3)), ((1,2),), ((2,3),))
    coefficients = union_coefficients(5, groups)
    for phase in range(32):
        kept = any(all(((phase>>u) ^ (phase>>v)) & 1 == 0 for u,v in g) for g in groups)
        weights = sum(c for labels,c in coefficients if all(((phase>>u) ^ (phase>>v)) & 1 == 0
                      for u in range(5) for v in range(u) if labels[u] == labels[v]))
        assert kept == weights
    print("complete conditional spin draws", samples, flush=True)


def insert_hot_diamond(height, length):
    """Keep the grid cycle and put a hot diamond on one original seam."""
    original, _, size = grid_cycle(height, length)
    graph = original.copy()
    n = len(graph)
    u, v = next((u,v) for u,v in graph.edges() if {u//size,v//size} == {0, 1})
    graph.remove_edge(u,v)
    graph.add_edges_from((n+i,n+j) for i,j in nx.complete_graph(4).edges() if (i,j) != (0,1))
    graph.add_edges_from(((n,u),(n+1,v)))
    assert nx.check_planarity(graph)[0] and set(dict(graph.degree()).values()) == {3}
    high = {v for v in original if (v//size) % 2} | set(range(n,n+4))
    field = sum(1 << v for v in high)
    for j,(a,b) in enumerate(graph.edges()):
        if (a < n) != (b < n):
            mark = 37 if a >= n else 1154
        else:
            mark = 4095 if a in high and b in high else 37 if (a in high) != (b in high) else 0
        field |= mark << (len(graph)+12*j)
    return graph, field, n


def growing():
    for height, length in ((1,4),(2,4)):
        graph, field, first = insert_hot_diamond(height, length)
        law = make_law(CyclicSpinLaw, graph, field, Fraction(1, 256))
        columns = [int(v in (first,first+1)) for v in range(law.N)]
        model = MeasuredSpinMinima(law, columns, 1)
        sections = model.measure()
        assert sections[0] == (law.floor,law.g) and sections[1][0] == law.floor+1
        assert law.price <= 7 and law.join.width == 2
        print("grid height, bricks, old sites, local price, sector gap, bit length of sector-one count",
              height,length,law.n,law.price,sections[1][0]-law.floor,sections[1][1].bit_length(),flush=True)


def test_split_paths():
    """Arbitrary placements of the original pair rows between the two endpoint unaries."""
    rng = Random(97862)
    tested = 0
    for side in range(2,10):
        grid = nx.grid_2d_graph(side,side)
        site = {v:i for i,v in enumerate(sorted(grid))}
        for _ in range(32):
            order = sorted(grid, key=lambda _: rng.random())
            red = set(order[:len(order)//2])
            mixed = [r for r in range(side) if 0 < sum((r,c) in red for c in range(side)) < side]
            if 4*len(mixed) >= side:
                lines = [[(r,c) for c in range(side)] for r in mixed]
            else:
                lines = [[(r,c) for r in range(side)] for c in range(side)]
            rank = {}
            for line in lines:
                # Choose the first adjacent change of color on the line. Its rich
                # subdivision has two internal path sites, private to this edge.
                (u,v), = [(u,v) for u,v in zip(line,line[1:]) if (u in red)!=(v in red)][:1]
                if v in red:
                    u,v = v,u
                edge = min(site[u],site[v])*side**2+max(site[u],site[v])
                a,b = side**2+2*edge, side**2+2*edge+1
                path = (site[u],a,b,site[v])
                left, right = 1<<site[u], 1<<site[v]
                for x,y in zip(path,path[1:]):
                    pair = (1<<x) ^ (1<<y)
                    if rng.randrange(2):
                        left ^= pair
                    else:
                        right ^= pair
                assert left == right and left.bit_count()%2 == 1
                assert basis_insert(rank,left)
            assert len(rank)*4 >= side
            tested += 1
    print("half-grid cuts, including independent splits of path rows",tested,flush=True)


if __name__ == "__main__":
    small()
    growing()
    test_split_paths()
