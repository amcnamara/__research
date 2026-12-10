"""Check the interface against bare physical rank, complementary edge states and full words."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx
import numpy as np

from blind_hall_coverage_on_a_fixed_square_support import square_blocks
from blind_square_completions_on_components_of_four_vertices import edge_mask, missing_edges, square_completion
from check_circulation_and_disjoint_paths_on_fixed_hall_hosts import physical_scores
from check_fair_bare_hall_mass_on_recovered_planar_rotations import plane_rotations, series_parallel
from check_named_hall_cuts_with_one_unmatched_pair import legal
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from off_face_hall_sampling_on_recovered_planar_rotations import (
    OffFaceHall, joint_choices, split_common_face_with_triangle, terminal_blocks,
)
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
    terminal_supports = 0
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
            if spherical:
                for size, graph_edges in ((len(groups), edges), (len(faces), dual)):
                    for start, end in combinations(range(size), 2):
                        network = size, graph_edges, start, end
                        if not possible(*network):
                            continue
                        truth = [connects(network, m) for m in range(1 << h)]
                        needed = {e for e in range(h) if any(truth[m] != truth[m ^ (1 << e)]
                                                               for m in range(1 << h))}
                        blocks = terminal_blocks(*network)
                        assert {e for ids in blocks for e in ids} == needed
                        terminal_supports += 1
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
    print("Terminal-path edge supports compared with every independent influence", terminal_supports, flush=True)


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
        host = PermissionHost(vertices, n+1)
        def suffix(permissions):
            enabled = [int(j < 2*n and (i >= n or j < n or ((permissions >> (n*i+j-n)) & 1)))
                       for i, j in combinations(range(vertices), 2)]
            return list(host.printed_permissions(enabled))
        original = suffix(y)
        rows = host.clauses
        rows.extend(original)
        rng.shuffle(rows)
        for j in range(0, len(rows), 1009):
            rows[j] = tuple(reversed(rows[j]))
        actual = OffFaceHall.from_numbered_rows(vertices, iter(rows))
        assert actual.chart.rho == app.chart.rho and actual.chart.corners == app.chart.corners
        assert actual.common == app.common and actual.single == app.single
        guess, word = actual.conditioned(rng)
        state = recovered_bits(actual.chart, guess)
        bad = physical_guess(actual.chart, state ^ 1)
        assert actual.chart.named(state ^ 1) is None
        chosen = {i+1 for i in range(2*n) if (word >> i) & 1}
        bits = host.lift(chosen) + bytearray(3*len(host.permissions))
        fields = np.frombuffer(bits, dtype=np.uint8)
        def losses(clauses):
            cost = 0
            for start in range(0, len(clauses), 16384):
                signed = np.asarray(clauses[start:start+16384], dtype=np.int32)
                cost += np.count_nonzero(~np.any(fields[np.abs(signed)] ^ (signed < 0), axis=1))
            return int(cost)
        initial = losses(rows)
        unchanged = initial - losses(original)
        costs = [initial, unchanged + losses(suffix(y & ~guess)), unchanged + losses(suffix(y & ~bad))]
        assert costs == [0, 0, 1]
        print("Fully shuffled original signed rows, returned word bits, literal losses",
              len(rows), len(bits)-1, costs, flush=True)
        del rows, host


def pin_controls(app, permissions):
    c = app.chart
    allowed = [s for s in range(1 << c.h) if c.named(s) is not None]
    rng = Random(6915)
    zero = count = 0
    for values in product((-1, 0, 1), repeat=min(c.h, 4)):
        pins = {e: b for e, b in enumerate(values) if b >= 0}
        meet = [s for s in allowed if all(((s >> e) & 1) == b for e, b in pins.items())]
        installed_blocks = []
        for e, (rows, cols) in enumerate(square_blocks((c.n-1)//8)):
            if e in pins:
                installed_blocks.extend(((r,), (cols[i ^ pins[e]],)) for i, r in enumerate(rows))
            else:
                installed_blocks.append((rows, cols))
        witness = square_completion(c.n, permissions, blocks=installed_blocks)
        assert bool(witness) == bool(meet)
        if witness:
            assert recovered_bits(c, witness[0]) in meet and legal(c.n, permissions & ~witness[0], witness[1])
        expected = Fraction(len(meet), 1 << (c.h-len(pins)))
        assert app.estimate_mass(exact_reliability, pins=pins) == expected
        result = app.conditioned(rng, exact_reliability, pins=pins)
        if meet:
            guess, word = result
            assert recovered_bits(c, guess) in meet and legal(c.n, permissions & ~guess, word)
        else:
            assert result is None
            zero += 1
        count += 1
    print("Feasible/zero pinned physical conditionings", count-zero, zero, flush=True)


def non_dyadic_tape_law(app):
    # One shared six-edge block, 33 acceptable states and two free padding bits.
    good = len(tuple(joint_choices(*app.common[0])))
    assert good == 33 and not app.single and len(app.free) == 2
    bits = (8*good-1).bit_length()
    counts = Counter()
    class Tape:
        def __init__(self, a, b):
            self.draws = [(2, b), (bits, a)]
        def getrandbits(self, width):
            expected, value = self.draws.pop()
            assert expected == width
            return value
    for a in range(1 << bits):
        for b in range(4):
            tape = Tape(a, b)
            matching, _ = app.conditioned(tape, exact_reliability, Fraction(1, 8))
            assert not tape.draws
            counts[matching] += 1
    assert len(counts) == good*4
    tv = sum(abs(Fraction(k, 4 << bits) - Fraction(1, 4*good)) for k in counts.values())/2
    assert tv == Fraction(17, 1056)
    print("Exact distribution on bounded independent fair tapes, named permutations and TV",
          4 << bits, len(counts), tv, flush=True)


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


def triangle_transfer():
    for rotation, s, t in (([(0, 2), (1, 3)], 0, 3), ([(0,), (1, 2), (3, 4), (5,)], 0, 5)):
        n, y = write_corners(rotation, s, t)
        old = OffFaceHall(n, y)
        new_n, new_y = split_common_face_with_triangle(n, y)
        new = OffFaceHall(new_n, new_y)
        assert new.chart.reason and not new.common
        assert new.primal[2] != new.primal[3] and new.dual[2] != new.dual[3]
        assert new.estimate_mass(series_parallel) == Fraction(7, 8)*old.estimate_mass(series_parallel)
        h = old.chart.h
        fibers = Counter()
        for state in range(1 << new.chart.h):
            original = state & ((1 << h)-1)
            result = new.chart.named(state)
            assert bool(result) == (bool(old.chart.named(original)) and (state >> h) & 7 != 7)
            if result:
                assert legal(new_n, new_y & ~result[0], result[1])
                fibers[original] += 1
        assert set(fibers.values()) == {14}
        print("Raw triangle transfer, old and new side, old accepted states, extensions per state",
              n, new_n, len(fibers), 14, flush=True)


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
    pin_controls(p, y)
    signed_reader(p, y, Random(7293))
    assert raw_census([(0,1,2), (3,)], 0, 3)[2] == Fraction(1, 4)
    assert raw_census([(0,2), (1,3)], 0, 2)[2] == Fraction(3, 4)
    separate, y, q = raw_census(*parallel_and_path(2, 2))
    assert q == Fraction(7, 64)
    pin_controls(separate, y)
    assert raw_census(*nested_lenses(4))[2] == Fraction(1, 16)
    tetra = plane_rotations(nx.complete_graph(4))
    for s, t in ((0, 1), (0, 3), (0, 5)):
        app, _, q = raw_census(tetra, s, t)
        if q == Fraction(33, 64):
            non_dyadic_tape_law(app)
    degenerate_inputs()
    triangle_transfer()
    growing_controls()
