"""Check the interface against bare physical rank, complementary edge states and full words."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from random import Random

import networkx as nx

from blind_square_completions_on_components_of_four_vertices import edge_mask, missing_edges
from check_circulation_and_disjoint_paths_on_fixed_hall_hosts import physical_scores
from check_fair_bare_hall_mass_on_recovered_planar_rotations import plane_rotations, series_parallel
from check_named_hall_cuts_with_one_unmatched_pair import legal
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from off_face_hall_sampling_on_recovered_planar_rotations import OffFaceHall, joint_choices
from planar_reliability_from_bare_hall_permissions import orbits, possible, write_corners


def parallel_and_path(m, length):
    """A path outside a bundle of 2m parallel edges on the sphere."""
    r = 2*m
    rotations = [tuple(range(0, 2*r, 2)) + (2*r,), tuple(range(2*r-1, 0, -2))]
    rotations.extend((2*r+2*i-1, 2*r+2*i) for i in range(1, length))
    rotations.append((2*(r+length)-1,))
    return rotations, 2*(m-1), rotations[-1][0]


def nested_lenses(count):
    rotations = [(0, 2)]
    rotations.extend((4*i-3, 4*i-1, 4*i, 4*i+2) for i in range(1, count))
    rotations.append((4*count-3, 4*count-1))
    return rotations, 2, 4*count-1


def physical_guess(chart, state):
    return edge_mask(chart.n, ((r, chart.cols[d ^ ((state >> (d//2)) & 1)])
                               for d, r in enumerate(chart.rows)))


def recovered_bits(chart, matching):
    return sum(((matching >> (chart.n*chart.rows[d] + chart.cols[d ^ 1])) & 1) << (d//2)
               for d in range(0, 2*chart.h, 2))


def connects(graph, state):
    v, edges, s, t = graph
    return possible(v, (e for i, e in enumerate(edges) if (state >> i) & 1), s, t)


def exact_reliability(vertices, edges, s, t, relative_error, failure):
    graph = vertices, edges, s, t
    return Fraction(sum(connects(graph, state) for state in range(1 << len(edges))), 1 << len(edges))


def small_rotations():
    """Compare the corner partition for every rotation on up to three labelled edges."""
    spheres = handles = checks = pairs_that_need_both = disagreements_on_handles = 0
    for h in range(1, 4):
        for rho in permutations(range(2*h)):
            groups, vertex = orbits(rho)
            faces, face = orbits([d ^ 1 for d in rho])
            edges = [(vertex[2*i], vertex[2*i+1]) for i in range(h)]
            dual = [(face[2*i], face[2*i+1]) for i in range(h)]
            full = nx.Graph()
            full.add_nodes_from(range(len(groups)))
            full.add_edges_from(edges)
            spherical = len(groups) - h + len(faces) == 2*nx.number_connected_components(full)
            spheres += spherical
            handles += not spherical
            for state in range(1 << h):
                _, circle = orbits([d ^ ((state >> (d//2)) & 1) for d in rho])
                for a, b in combinations(range(2*h), 2):
                    p = connects((len(groups), edges, vertex[a], vertex[b]), state)
                    d = connects((len(faces), dual, face[a], face[b]), ~state)
                    same = circle[a] == circle[b]
                    if spherical:
                        assert (p and d) == same
                        checks += 1
                        pairs_that_need_both += (p != d)
                    else:
                        disagreements_on_handles += (p and d) != same
    assert pairs_that_need_both and disagreements_on_handles
    print("All labelled rotations through three edges, spherical/positive genus, spherical "
          "corner-state comparisons, one-sided discrepancies, handle counterexamples",
          spheres, handles, checks, pairs_that_need_both, disagreements_on_handles, flush=True)


def raw_census(rotations, s, t):
    n, y = write_corners(rotations, s, t)
    app = OffFaceHall(n, y)
    c = app.chart
    assert c.constant is None
    fixed = tuple(missing_edges(n, y))
    counts = Counter()
    common = [(p.ids, set(joint_choices(p, d))) for p, d in app.common]
    for state in range(1 << c.h):
        guess = physical_guess(c, state)
        graph = nx.Graph()
        graph.add_nodes_from(range(2*n))
        graph.add_edges_from((i, n+j) for i, j in fixed)
        graph.add_edges_from((r, n+c.cols[d ^ ((state >> (d//2)) & 1)]) for d, r in enumerate(c.rows))
        physical = len(nx.bipartite.maximum_matching(graph, top_nodes=range(n))) < 2*n
        both = connects(app.primal, state), connects(app.dual, ~state)
        factored = True
        for ids, options in common:
            local = sum(((state >> e) & 1) << i for i, e in enumerate(ids))
            factored &= local in options
        for block, dual in app.single:
            local = sum(((state >> e) & 1) << i for i, e in enumerate(block.ids))
            factored &= connects(block.graph, ~local if dual else local)
        result = c.named(state)
        assert physical == bool(result) == c.same_boundary(state) == all(both) == bool(factored)
        if result:
            assert result[0] == guess and legal(n, y & ~guess, result[1])
        counts[both] += 1
    exact = Fraction(counts[True, True], 1 << c.h)
    assert app.estimate_mass(exact_reliability) == exact
    print("Raw board, relevant block sizes on both paths, four joint counts 00/01/10/11, mass",
          n, [len(p.ids) for p, _ in app.common],
          [counts[a,b] for a in (False, True) for b in (False, True)], exact, flush=True)
    return app, y, exact


def signed_reader(app, y, rng):
    n = app.chart.n
    for vertices in (2*n+1, 2*n+2):
        rows = []
        for k, (i, j) in enumerate(combinations(range(vertices), 2)):
            enabled = j < 2*n and (i >= n or j < n or ((y >> (n*i+j-n)) & 1))
            rows.extend(addressed_permission(vertices, k, enabled, False)[1])
        rng.shuffle(rows)
        for j in range(0, len(rows), 7):
            rows[j] = tuple(reversed(rows[j]))
        actual = OffFaceHall.from_numbered_rows(vertices, rows)
        assert actual.chart.rho == app.chart.rho and actual.chart.corners == app.chart.corners
        assert actual.common == app.common and actual.single == app.single
        guess, word = actual.conditioned(rng, exact_reliability)
        state = recovered_bits(actual.chart, guess)
        bad = physical_guess(actual.chart, state ^ 1)
        assert actual.chart.named(state ^ 1) is None
        assert physical_scores(n, [y, y & ~guess, y & ~bad], word, vertices) == [0, 0, 1]


def degenerate_inputs():
    n, y = write_corners([(0,), (1,), (2,), (3,)], 0, 2)
    separated = OffFaceHall(n, y)
    assert separated.estimate_mass(series_parallel) == 0
    assert separated.conditioned(Random(3), series_parallel) is None
    full = (1 << (n*n))-1
    yes = OffFaceHall(n, full ^ edge_mask(n, [(i, i) for i in range(n-1)]))
    no = OffFaceHall(n, full ^ edge_mask(n, [(i, i) for i in range(1, n)]))
    assert yes.estimate_mass(series_parallel) == 1 and no.estimate_mass(series_parallel) == 0
    assert yes.conditioned(Random(3), series_parallel) and no.conditioned(Random(3), series_parallel) is None
    n, y = write_corners([(0, 2, 1, 3)], 0, 2)
    try:
        OffFaceHall(n, y)
    except ValueError as err:
        assert "positive genus" in str(err)
    else:
        raise AssertionError("an actual handle was treated as a sphere")


def growing_controls():
    rng = Random(762911)
    m, length = 20, 40
    n, y = write_corners(*parallel_and_path(m, length))
    app = OffFaceHall(n, y)
    assert app.chart.reason and not app.common
    exact = Fraction((1 << (m+1))-1, 1 << (2*m+length))
    assert app.estimate_mass(series_parallel) == exact
    def biased(v, edges, s, t, rel, failure):
        estimate = series_parallel(v, edges, s, t, rel, failure)
        return estimate * (1 + rel)
    assert abs(app.estimate_mass(biased, Fraction(1, 25)) / exact - 1) <= Fraction(1, 25)
    reports = set()
    for _ in range(96):
        guess, word = app.conditioned(rng, series_parallel)
        bits = recovered_bits(app.chart, guess)
        assert legal(n, y & ~guess, word) and connects(app.primal, bits) and connects(app.dual, ~bits)
        reports.add(bits)
    # On a failed numeric report, exact graph feasibility still keeps all names legal.
    all_zero = lambda *args: 0
    guess, word = app.conditioned(rng, all_zero)
    assert legal(n, y & ~guess, word)
    print("Growing separate primal/dual blocks, original mass, distinct among 96 reports",
          n, exact, len(reports), flush=True)

    t = 40
    n, y = write_corners(*nested_lenses(t))
    chain = OffFaceHall(n, y)
    assert len(chain.common) == t and all(len(p.ids) == 2 for p, _ in chain.common)
    assert not chain.single and not chain.free
    def unused(*args):
        raise AssertionError("nested lenses need no reliability estimate")
    assert chain.estimate_mass(unused) == Fraction(1, 1 << t)
    reports = set()
    for _ in range(192):
        guess, word = chain.conditioned(rng, unused)
        state = recovered_bits(chain.chart, guess)
        assert all(((state >> (2*i)) & 3) in (1, 2) for i in range(t))
        assert legal(n, y & ~guess, word)
        reports.add(state)
    bad = physical_guess(chain.chart, state ^ 1)
    assert chain.chart.named(state ^ 1) is None
    for vertices in (2*n+1, 2*n+2):
        assert physical_scores(n, [y, y & ~guess, y & ~bad], word, vertices) == [0, 0, 1]
    print("Growing common edge total, per-block enumeration, distinct among 192 named "
          "reports, exact mass", 2*t, 4*t, len(reports), Fraction(1, 1 << t), flush=True)

    r = 80
    bundle = [tuple(range(0, 2*r, 2)), tuple(range(2*r-1, 0, -2))]
    large = OffFaceHall(*write_corners(bundle, r-2, 1))
    assert len(large.common) == 1 and len(large.common[0][0].ids) == r
    print("Single parallel block, common edges in one enumeration", r, flush=True)


if __name__ == "__main__":
    small_rotations()
    p, y, q = raw_census([(0,2), (1,3)], 0, 1)
    assert q == Fraction(1, 2) and list(joint_choices(*p.common[0])) == [1, 2]
    signed_reader(p, y, Random(7293))
    assert raw_census([(0,1,2), (3,)], 0, 3)[2] == Fraction(1, 4)
    assert raw_census([(0,2), (1,3)], 0, 2)[2] == Fraction(3, 4)
    assert raw_census(*parallel_and_path(2, 2))[2] == Fraction(7, 64)
    assert raw_census(*nested_lenses(4))[2] == Fraction(1, 16)
    tetra = plane_rotations(nx.complete_graph(4))
    for s, t in ((0, 1), (0, 3), (0, 5)):
        raw_census(tetra, s, t)
    degenerate_inputs()
    growing_controls()
