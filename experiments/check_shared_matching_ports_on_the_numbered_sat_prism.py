"""Actual shared-port observations, size and joint law checks, registered literal replays."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from random import Random
from types import SimpleNamespace

import networkx as nx

from all_matching_sizes_on_measured_sat_prism_ports import MonomerShore, ReceivedMonomerReference
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count, spins
from conditioning_on_exceptional_vertices_in_numbered_prism_laws import ExceptionalHardCore, exception_reference
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations, port_layout
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import (
    EmptyShore, MatchingShore, ReceivedMatchingReference, exact_permanent,
)
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference, GuardedPrism, ThreeFillShore


def active(prism, j):
    u, _ = list(prism.edges())[j]
    return len(prism)+12*j+(0 if nx.bipartite.color(prism)[u] else 5)


def board(side, *, tilt=None, chain=0):
    g = nx.convert_node_labels_to_integers(nx.line_graph(nx.complete_bipartite_graph(side, side)),
                                          ordering="sorted")
    relations = [((u, 0), (v, 0)) for u, v in sorted(g.edges)]
    job = GuardedPrism(None, *port_layout(len(g), relations, reserve=0))
    if tilt is None:
        return job
    if not chain:
        # Both source indicators at a given vertex now have the same sign.
        assert side == 2
        change = {3+2*u+int((u in (0, 3)) == tilt) for u in g}

        def switch(tap):
            a, b = tap
            return a, b ^ int((a-len(job.prism))//12 in change)

        job.checks = tuple((a, b, switch((a, h))[1] ^ switch((b, 0))[1]) for a, b, h in job.checks)
        job.probe = switch(job.probe)
        job.taps = tuple(map(switch, job.taps))
        return job
    # Attach the remaining socket of the zeroth chain to fresh copies of its value.
    used = job.prism.number_of_edges()-job.spare
    job = GuardedPrism(None, *port_layout(len(g), relations, 2*((used+chain+5)//6), 0))
    a = active(job.prism, 3+2*(side-1)-1)
    u, offset = a+2, 0  # odd index, third socket, hence it reads the bit itself
    checks = list(job.checks)
    for j in range(used, used+chain):
        a = active(job.prism, j)
        checks.append((u, a+3, offset ^ tilt))
        u, offset = a+4, tilt
    job.checks = tuple(checks)
    job.spare -= chain
    return job


def arguments(job):
    assert 2*len(job.checks) == len({v for a, b, _ in job.checks for v in (a, b)})
    assert all(job.probe[0] not in (a, b) for a, b, _ in job.checks)
    law = SimpleNamespace(ends=tuple(job.prism.edges()), n=len(job.prism))
    old = sum(1 << v for v, bit in nx.bipartite.color(job.prism).items() if bit)
    logical = [(None, (1 << u) | (1 << v), rhs) for u, v, rhs in job.checks]
    return law, old, logical


def reject(reason, operation, *args, **kwargs):
    try:
        operation(*args, **kwargs)
    except ValueError as exc:
        assert reason in str(exc), exc
        return
    raise AssertionError("expected refusal: "+reason)


def port_count(job):
    law, old, rows = arguments(job)
    p, off = job.probe
    sh = MonomerShore(law, old, rows)
    den = sh.mass(exact_permanent)
    yes = MonomerShore(law, old, rows+[(None, 1 << p, 1 ^ off)])
    return yes.mass(exact_permanent)/den


def growing():
    for side in range(2, 9):
        job = board(side)
        args = arguments(job)
        sh = MonomerShore(*args)
        assert nx.is_isomorphic(sh.graph, nx.complete_bipartite_graph(side, side))
        counts = [comb(side, k)**2 * factorial(k) for k in range(side+1)]
        assert sh.masses(exact_permanent) == {k: job.ground_factor*w for k, w in enumerate(counts)}
        reject("not a signed exact-one", MatchingShore, *args)
        g = nx.convert_node_labels_to_integers(nx.line_graph(sh.graph))
        if side >= 5:
            reject("no deletion set", ExceptionalHardCore, g, (1,)*len(g))
        elif side == 4:
            assert len(ExceptionalHardCore(g, (1,)*len(g)).exceptions) == 4
        without = sum(comb(side-1, k)**2 * factorial(k) for k in range(side))
        b = sum(counts)-without
        assert port_count(job) == F(without, sum(counts))
        if side == 4:
            assert (sum(counts), without) == (209, 34)
        t = 4*side
        jobs = [board(side, tilt=i, chain=t) for i in (0, 1)]
        assert jobs[0].probe == jobs[1].probe
        assert sum(c != d for c, d in zip(jobs[0].checks, jobs[1].checks, strict=True)) == 1
        assert all(c[:2] == d[:2] for c, d in zip(jobs[0].checks, jobs[1].checks, strict=True))
        for i, item in enumerate(jobs):
            low, high = without << (i*t), b << ((1-i)*t)
            assert port_count(item) == F(low, low+high)
            sh = MonomerShore(*arguments(item))
            word = sh.draw(exact_permanent, Random(1337+i))
            assert all(((word >> u)^(word >> v)^rhs) & 1 == 0 for u, v, rhs in item.checks)
        print("board side, size counts, one-link length", side, counts, t, flush=True)


def local():
    pairs = list(combinations(range(3), 2))
    signs = list(product((0, 1), repeat=2))
    stats = Counter()
    for spec in product([None]+signs, repeat=3):
        for last in [None]+list(product((0, 1), repeat=3)):
            rows = [tuple(zip(edge, pattern, strict=True)) for edge, pattern in zip(pairs, spec, strict=True)
                    if pattern is not None]
            if last is not None:
                rows.append(tuple(enumerate(last)))
            job = GuardedPrism(None, *port_layout(3, rows, reserve=0))
            args = arguments(job)
            total = 0
            for bits in product((0, 1), repeat=3):
                scores = [sum(bits[v]^s for v, s in row) for row in rows]
                total += all(t <= 1 and (len(row) < 3 or t) for t, row in zip(scores, rows, strict=True))
            assert ThreeFillShore(*args).count == total*job.ground_factor
            try:
                sh = MonomerShore(*args)
            except EmptyShore:
                assert total == 0
                stats["empty"] += 1
            except ValueError as error:
                assert "resource" in str(error) or "clique" in str(error), error
                stats["outside"] += 1
            else:
                assert sh.mass(exact_permanent) == total*job.ground_factor
                stats["accepted"] += 1
                stats["with opposite signs"] += len(sh.required) > int(last is not None)
                w = sh.draw(exact_permanent, Random(2000+stats["accepted"]))
                assert all(((w >> a)^(w >> b)^r) & 1 == 0 for a, b, r in job.checks)
    for q in range(5):
        constraints = list(combinations(range(4), 2)) + list(combinations(range(4), 3))[:q]
        rows = [tuple((v, 0) for v in c) for c in constraints]
        job = GuardedPrism(None, *port_layout(4, rows, reserve=0))
        args = arguments(job)
        if q == 4:
            reject("no matching saturates", MonomerShore, *args)
        else:
            assert MonomerShore(*args).mass(exact_permanent) == (5, 3, 2, 1)[q]*job.ground_factor
    for g, reason in [(nx.cycle_graph(5), "nonbipartite"), (nx.star_graph(3), "more than two"),
                      (nx.diamond_graph(), "single clique")]:
        job = GuardedPrism(None, *port_layout(len(g), [((a, 0), (b, 0)) for a, b in g.edges], reserve=0))
        reject(reason, MonomerShore, *arguments(job))
    print("three-variable signed systems, four nested exact requests and boundary tests", stats, flush=True)


class TakePositiveGap(Random):
    """Exhibit a legal accepted positive-energy draw. The other named lanes remain random."""
    def __init__(self, model):
        super().__init__(812)
        self.bits = model.fiber.uniform_logical(Random(9391))
        self.gap = model.law.energy(self.bits)-model.law.floor
        assert self.gap > 0
        self.steps = 0

    def getrandbits(self, k):
        if self.steps == 1:
            assert 0 <= self.bits < 1 << k
            return self.bits
        return super().getrandbits(k)

    def randrange(self, stop):
        self.steps += 1
        assert stop > 0 and self.steps <= 2
        return stop-1 if self.steps == 1 else 0


def named_word(reader, case, pins, obs, named):
    price, word = reader.native.complete(named)
    assert all(word[v] == b for v, b in pins.items())
    assert all(word[u]^word[v] == b for (u, v), b in obs)
    assert literal_loss(case.native.printed, word, set(word)) == price
    return price, word


def physical(decorated):
    jobs = [board(2, tilt=i) for i in (0, 1)]
    prism = jobs[0].prism
    rich, _ = triangle_rich_cubic(prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=9101+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(912)))
    R = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**R
    prices = ObservedFramePrices.received(reader)
    settings = [job.physical(case) for job in jobs]
    assert settings[0][1] == settings[1][1]
    assert [s for s, _ in settings[0][0]] == [s for s, _ in settings[1][0]]
    changed = sum(b != c for (_, b), (_, c) in zip(settings[0][0], settings[1][0], strict=True))
    assert changed == 9
    words, expected = [], []
    for i, (job, h, (obs, probe)) in enumerate(zip(jobs, (320, 5), settings, strict=True)):
        assert len(obs) == 434 and len({a for pair, _ in obs for a in pair}) == 2*len(obs)
        assert not set(probe).intersection(pins) and all(set(probe).isdisjoint(s) for s, _ in obs)
        reject("not a signed exact-one", ReceivedMatchingReference, reader, pins, obs, weight=weight)
        reject("factor through" if decorated else "unexpected measured logical site",
               exception_reference, reader, pins, obs, weight=weight)
        model = ReceivedMonomerReference(reader, pins, obs, weight=weight)
        sh, = model.shores
        assert sh.masses(exact_permanent) == {0: 11664, 1: 99144, 2: 187353}
        assert sorted(w for _, _, _, w in sh.ports) == [F(1,4), F(1,4), 4, 4]
        reject("too many nonunit", ExceptionalHardCore, nx.cycle_graph(4), [w for _, _, _, w in sh.ports])
        old = ComparedPrismReference(reader, pins, obs, weight=weight)
        assert old.g == sh.mass(exact_permanent) == 729*409
        assert model.fiber.logical_count == 1 << 214 and model.fiber.lift_count == 1 << 6192
        assert model.law.q == weight < F(1, 1 << (7*R))
        joint = []
        for a, b in product((0, 1), repeat=2):
            fixed = obs+(((probe[0],), a), ((probe[1],), b))
            fiber = NamedParityFiber(reader.native, model.ref, fixed)
            assert 2*fiber.lift_count == model.fiber.lift_count
            joint.append(F(sector_count(model, fiber), 2*old.g))
        assert joint == [F(h if a^b else 409-h, 818) for a, b in product((0, 1), repeat=2)]
        named = model.draw(Random(120+i))
        assert model.law.energy(spins(model, named)) == model.law.floor
        base, word = named_word(reader, case, pins, obs, named)
        values = [(sum(word[u] for u in names)+d)%2 for names, d in job.decoder(case)]
        edge = word[probe[0]] ^ word[probe[1]]
        assert values[0] == edge and not any(values[j] and values[k] for j in (0, 3) for k in (1, 2))
        free = ((1 << model.ref.sites)-1)^model.ref.pinned
        flipped = original_bits(reader, named^free)
        assert spins(model, named^free) == spins(model, named)
        assert all(flipped[u]^flipped[v] == b for (u, v), b in obs)
        assert all(flipped[v] != word[v] for v in probe)
        a, b, c = prices.prices(named).actual
        assert base == a+b+c
        words.append(word)
        expected.append(R*(a+b)+c)
        print("format, probe, changed RHS, joint numerators /818, competing widths, selected board, short cost",
              decorated, probe, changed, [int(w*818) for w in joint],
              [s.width for s in old.minima.shores], values, base, flush=True)
        if i == 0:
            tape = TakePositiveGap(model)
            hot = model.draw(tape)
            assert tape.steps == 2 and spins(model, hot) == tape.bits
            cost, _ = named_word(reader, case, pins, obs, hot)
            print("prescribed accepted gap and literal short cost", tape.gap, cost, flush=True)

    P, sites, rows, scores = checked_repeated_words(reader.native, reader.fibers.pinned, R, words)
    assert R == 487 and P == 389310 and tuple(expected) == scores
    print("registered layout, repetition, pivots, sites, rows, losses, strict passes", decorated, R, P,
          sites, rows, scores, [16*loss < 45*P for loss in scores], flush=True)

    # Two sources each use their first state. The opposite shore admits all 3^18 words.
    checks = [(active(prism, j)+3, active(prism, 2)+5+j, 1) for j in (0, 1)]
    obs = physical_port_equations(case, checks)
    model = ReceivedMonomerReference(reader, pins, obs, weight=weight)
    old = ComparedPrismReference(reader, pins, obs, weight=weight)
    masses = [s.mass(exact_permanent) for s in model.shores]
    assert masses == old.minima.weights and sorted(masses) == [5*3**15, 3**18]
    print("two-shore fraction", min(masses)/sum(masses), flush=True)


if __name__ == "__main__":
    growing()
    local()
    for layout in (False, True):
        physical(layout)
