"""Recover weighted Hasse grids and test all measured words on the numbered prisms."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, prod
from random import Random

import networkx as nx

from all_matching_sizes_on_measured_sat_prism_ports import MonomerShore
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_required_triangles_in_recovered_prism_line_graphs import flip, widths
from check_shared_matching_ports_on_the_numbered_sat_prism import active, arguments, reject
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins, sector_count
from disjoint_name_pairs_at_the_original_planar_sat_floor import port_layout
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from mixed_private_gates_from_received_prism_observations import PrivateGateShore
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from nested_coverage_in_measured_prism_conflicts import NestedShore
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, exact_permanent
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from required_cliques_in_signed_measured_prism_conflicts import ConflictShore
from required_triangles_in_line_graphs_of_measured_prism_ports import TriangularShore
from scaling_conflicting_ports_in_the_numbered_prism import ScaledShore
from signed_prism_ports_as_general_perfect_matchings import GeneralShore, exact_count
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference, GuardedPrism, ThreeFillShore
from weighted_order_ideals_on_measured_prism_implications import (
    IdealShore, ReceivedIdealReference, WeightedIdeals, transitively_orient,
)


def hasse(r):
    return [(u, v) for u in range(r*r) for v in (u+1, u+r)
            if v < r*r and (v == u+r or (u+1) % r)]


def print_arcs(n, arcs, gauge=None, side=None, probe=0):
    if gauge is None:
        gauge = [0]*n
    rows = [((v, gauge[v]), (u, 1 ^ gauge[u])) for u, v in arcs]
    return GuardedPrism(None, *port_layout(n, rows, side, reserve=probe))


def append_bias(job, tap, h, length):
    u, sign = tap
    first = job.prism.number_of_edges()-job.spare
    assert 0 < length <= job.spare
    for j in range(first, first+length):
        v = active(job.prism, j)
        job.checks += ((u, v+3, sign ^ h),)
        u, sign = v+4, h
    job.spare -= length


def small(kind, h):
    if kind == "diamond":
        arcs = hasse(2)
        job = print_arcs(4, arcs)
        append_bias(job, (active(job.prism, 4)+2, 0), h, 3)
    else:
        assert kind == "chain"
        arcs = list(combinations(range(4), 2))
        job = print_arcs(4, arcs)
        flip(job, {4})  # Activity 1/4 on site zero.
        append_bias(job, (active(job.prism, 6)+2, 0), h, 1)
    assert job.spare == 0 and len(job.prism) == 12
    return job, arcs


def both():
    job = print_arcs(4, hasse(2))
    target = (1, 1, 0, 0)
    flip(job, {3+2*v+target[v] for v in range(4)})
    checks = list(job.checks[2:6])
    rest = iter(job.checks[6:])
    for j, (u, v) in enumerate(hasse(2), start=11):
        sockets = iter((5, 6))
        for bit in (target[v], 1-target[u]):
            a, _, d = next(rest)
            checks.append((a, active(job.prism, j)+(3 if bit else next(sockets)), d))
    assert next(rest, None) is None
    job.checks = tuple(checks)
    return job


def local():
    # Every permutation poset through order six, with independent dyadic prices.
    rng = Random(6246)
    systems = words = 0
    for n in range(7):
        for perm in permutations(range(n)):
            g = nx.empty_graph(n, create_using=nx.DiGraph)
            g.add_edges_from((u, v) for u, v in combinations(range(n), 2) if perm[u] < perm[v])
            w = {u: F(2)**rng.randint(-3, 3) for u in g}
            dp = WeightedIdeals(g, w)
            paid = Counter()
            for mask in range(1 << n):
                group = {u for u in g if mask >> u & 1}
                if any(u not in group and v in group for u, v in g.edges):
                    continue
                top = [u for u in group if not group.intersection(g[u])]
                top = [v for v in dp.last if v in top]
                last, charge, seen = None, F(1), set()
                for v in top:
                    charge *= dp.steps[v][last]/dp.last[last]
                    last = v
                    seen.update(dp.down[v])
                assert seen == group and charge == prod(w[u] for u in group)
                paid[last] += charge
                words += 1
            assert paid == dp.last and sum(paid.values()) == dp.total
            selected = dp.draw(rng)
            assert all(u in selected or v not in selected for u, v in g.edges)
            systems += 1
    print("permutation orders and fully priced ideals", systems, words, flush=True)
    # Independent orientation check on every unlabelled graph through six vertices.
    good = bad = 0
    for g in nx.graph_atlas_g():
        if len(g) > 6:
            break
        def works(p):
            rank = {u: i for i, u in enumerate(p)}
            return all(g.has_edge(x, z) or (rank[x] < rank[y]) == (rank[z] < rank[y])
                       for y in g for x, z in combinations(g[y], 2))
        expected = any(works(p) for p in permutations(g))
        try:
            order = transitively_orient(g)
        except ValueError:
            assert not expected
            bad += 1
        else:
            assert expected and works(nx.topological_sort(order))
            good += 1
    print("small graph orientations, refusals", good, bad, flush=True)


def unlabelled():
    # Ambiguous local polarity at a pin deduced only along a path.
    # A -> B -> C -> A cycle additionally forces three nonconstant sites equal.
    rows = [((0, 0), (1, 1)), ((1, 0), (2, 1)), ((2, 0), (0, 1)),
            ((3, 0), (2, 1)), ((3, 0), (4, 1)), ((4, 0), (5, 1)), ((5, 0), (3, 0))]
    job = GuardedPrism(None, *port_layout(6, rows, reserve=0))
    a = arguments(job)
    sh = IdealShore(*a)
    print("cycle and pin", sh.pins, sh.where, sh.count, flush=True)
    assert len(sh.pins) == 1 and not sh.local
    assert len(sh.poset) == 3 and sh.count == ThreeFillShore(*a).count
    # Arbitrary signs also test true empty shores and honest refusals.
    accepted = declined = empty = 0
    rng = Random(4907)
    for _ in range(96):
        rows = [tuple((v, rng.randrange(2)) for v in rng.sample(range(6), 2))
                for _ in range(rng.randrange(6, 21))]
        job = GuardedPrism(None, *port_layout(6, rows, reserve=0))
        a = arguments(job)
        expected = ThreeFillShore(*a).count
        try:
            sh = IdealShore(*a)
        except EmptyShore:
            assert expected == 0
            empty += 1
            continue
        except ValueError:
            assert expected > 0
            declined += 1
            continue
        accepted += 1
        assert expected == sh.count
        word = sh.draw(None, rng)
        assert all(((word >> u) ^ (word >> v)) & 1 == d for u, v, d in job.checks)
    print("scrambled signed ports with unpromised signs, solved, declined, empty",
          accepted, declined, empty, flush=True)
    # Standard example S3 has dimension three, even though its implication signs are clear.
    a = arguments(print_arcs(6, [(i, j+3) for i in range(3) for j in range(3) if i != j]))
    reject("transitive orientation", IdealShore, *a)
    assert ThreeFillShore(*a).count > 0


def tilted_grid(r, h):
    rng = Random(391*r)
    n = r*r
    # Only the forward checker sees the names, coordinates and sign bits.
    name = rng.sample(range(n), n)
    gauge = [rng.randrange(2) for _ in range(n)]
    arcs = [(name[u], name[v]) for u, v in hasse(r)]
    rng.shuffle(arcs)
    rows = []
    for u, v in arcs:
        row = ((v, gauge[v]), (u, 1 ^ gauge[u]))
        rows.append(row if rng.getrandbits(1) else row[::-1])
    hit, length = name[0], 5*r
    used = 3+2*n+len(rows)+length
    job = GuardedPrism(None, *port_layout(n, rows, 2*((used+5)//6), reserve=hit))
    assert job.source_edges == 2*n
    changes = set()
    w = [F(1) for _ in range(n)]
    for i in range(r):
        pos = i*r+(r-1-i)
        v = name[pos]
        changes.add(3+2*v+(gauge[v] ^ (i % 2)))
        w[pos] = F(4)**(1-2*(i % 2))
    flip(job, changes)
    # The minimum site has two uses and the probe. Its fourth tap has local offset zero.
    append_bias(job, (active(job.prism, 4+2*hit)+2, gauge[hit]), h, length)
    p, off = job.probe
    job.probe = p, off ^ gauge[hit]
    return job, w, name, gauge


def rowsum(r, w):
    # Independent partitions by weakly decreasing row lengths.
    last = [F(0)]*r+[F(1)]
    for i in range(r):
        last = [sum(last[j:])*prod(w[i*r:i*r+j]) for j in range(r+1)]
    return sum(last)


def growing(r):
    rng = Random(772+r)
    earlier = None
    for h in (0, 1):
        job, w, name, gauge = tilted_grid(r, h)
        if earlier is not None:
            assert earlier.probe == job.probe
            assert sum(x != y for x, y in zip(earlier.checks, job.checks, strict=True)) == 1
        earlier = job
        a = arguments(job)
        sh = IdealShore(*a)
        assert len(sh.poset) == r*r
        base = job.ground_factor*F(2)**sum(2*(i % 2)-1 for i in range(r))
        options = rowsum(r, w)-1
        assert rowsum(r, [F(1)]*(r*r)) == comb(2*r, r)
        assert 1 <= options < 2**(4*r)
        numerator = options*2**(5*r*h)
        denominator = numerator+2**(5*r*(1-h))
        p = F(numerator, denominator)
        assert abs(h-p) < F(1, 1 << r)
        assert sh.count == base*denominator
        # Pin the already reserved spin and derive the occupation fraction again.
        tap, off = job.probe
        yes = IdealShore(*a[:2], a[2]+[(None, 1 << tap, 1 ^ off)])
        assert yes.count == base*numerator
        if r <= 5:
            assert ThreeFillShore(*a).count == sh.count
        if r >= 3:
            prior_miss(a)
        for _ in range(6):
            word = sh.draw(None, rng)
            assert all(((word >> u) ^ (word >> v)) & 1 == d for u, v, d in job.checks)
            bits = [((word >> u) & 1) ^ offset ^ gauge[j] for j, (u, offset) in enumerate(job.taps)]
            values = [bits[v] for v in name]
            assert all(values[u] >= values[v] for u, v in hasse(r))
            assert values[0] == ((word >> tap) & 1) ^ off
        if h:
            print("grid, joins, widths, nonempty weight before switch bias, high probe", r, len(job.checks),
                  widths(*a), options, p, flush=True)


def prior_miss(a):
    reject("more than two nonunary", GeneralShore, *a)
    reject("more than two resource", MonomerShore, *a)
    reject("occupation gauge", NestedShore, *a)
    reject("occupation gauge", TriangularShore, *a)
    reject("no unique largest pair", PrivateGateShore, *a)
    reject("incompatible forbidden", ScaledShore, *a)


def physical(decorated):
    rich, _ = triangle_rich_cubic(small("diamond", 0)[0].prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=71822+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(9137)))
    prices = ObservedFramePrices.received(reader)
    R = 2*len(rich)+31
    q = grid_weight(COLD_CELL)**R
    for kind, joins, masses, probes in [
            ("diamond", 17, (5616, 17712), (F(5, 13), F(40, 41))),
            ("chain", 19, (2808, 2376), (F(5, 13), F(7, 11)))]:
        words, expected = [], []
        base, target = small(kind, 0)[0].physical(case)
        for h, (mass, p) in enumerate(zip(masses, probes, strict=True)):
            job, arcs = small(kind, h)
            obs, probe = job.physical(case)
            assert probe == target and len(set(obs)-set(base)) == h
            assert len(obs) == 30*joins+14 and len({v for s, _ in obs for v in s}) == 2*len(obs)
            assert [s for s, _ in obs] == [s for s, _ in base]
            assert not set(probe).intersection(pins) and all(set(probe).isdisjoint(s) for s, _ in obs)
            model = ReceivedIdealReference(reader, pins, obs, weight=q)
            sh, = model.shores
            assert sh.mass() == mass and len(sh.poset) == 4
            assert model.fiber.logical_count == 1 << (228-joins)
            assert model.fiber.lift_count == 1 << (29*228-29*joins-14)
            assert model.law.q == q < F(1, 1 << (7*R))
            a = model.law, sh.old, model.fiber.logical
            if kind == "chain":
                prior_miss(a)
            else:
                assert GeneralShore(*a).mass(exact_count) == MonomerShore(*a).mass(exact_permanent) == mass
                reject("occupation gauge", ConflictShore, *a)
            old = ComparedPrismReference(reader, pins, obs, weight=q)
            assert old.g == mass
            joint = []
            for x, y in product((0, 1), repeat=2):
                fixed = obs+(((probe[0],), x), ((probe[1],), y))
                fiber = NamedParityFiber(reader.native, model.ref, fixed)
                assert 2*fiber.lift_count == model.fiber.lift_count
                joint.append(F(sector_count(old, fiber), 2*mass))
            assert joint == [(1-p)/2, p/2, p/2, (1-p)/2]
            named = model.draw(Random(8841+h))
            assert model.law.energy(spins(model, named)) == model.law.floor
            cost, word = reader.native.complete(named)
            assert literal_loss(case.native.printed, word, set(word)) == cost
            assert all(word[u] == d for u, d in pins.items())
            assert all(word[u]^word[v] == d for (u, v), d in obs)
            bits = [(sum(word[v] for v in names)+d) % 2 for names, d in job.decoder(case)]
            assert all(bits[u] >= bits[v] for u, v in arcs)
            assert bits[0] == word[probe[0]] ^ word[probe[1]]
            x, y, z = prices.prices(named).actual
            assert cost == x+y+z
            words.append(word)
            expected.append(R*(x+y)+z)
            print(kind, decorated, probe, mass, joint, [s.width for s in old.minima.shores],
                  bits, cost, flush=True)
        P, sites, rows, scores = checked_repeated_words(reader.native, reader.fibers.pinned, R, words)
        assert R == 487 and P == 389310 and tuple(expected) == scores
        print(kind, "repeated", R, P, sites, rows, scores, [16*loss < 45*P for loss in scores], flush=True)

    obs, probe = both().physical(case)
    model = ReceivedIdealReference(reader, pins, obs, weight=q)
    old = ComparedPrismReference(reader, pins, obs, weight=q)
    masses = [s.mass() for s in model.shores]
    assert masses == old.minima.weights and sorted(masses) == [41553, 3**18]
    # The automatic opposite pattern includes the probe in every filling.
    p = F(3**18+41553-11664, sum(masses))
    joint = []
    for x, y in product((0, 1), repeat=2):
        fixed = obs+(((probe[0],), x), ((probe[1],), y))
        fiber = NamedParityFiber(reader.native, model.ref, fixed)
        joint.append(F(sector_count(old, fiber), 2*sum(masses)))
    assert joint == [(1-p)/2, p/2, p/2, (1-p)/2]
    print("two shores, smaller fraction, probe XOR and joint", min(masses)/sum(masses), p, joint,
          flush=True)


if __name__ == "__main__":
    local()
    unlabelled()
    for side in (2, 3, 4, 5, 8, 12):
        growing(side)
    for layout in (False, True):
        physical(layout)
