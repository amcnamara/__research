"""Blindly read matched, scrambled numbered prism inputs and compare their actual sectors and named lifts."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
from itertools import product
from random import Random
from struct import Struct
from types import SimpleNamespace
import sys

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from independent_sets_in_binary_measured_planar_sat_prisms import (
    EnumeratedFeatureReference, compile_independent_sets, read_vertices,
)
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from reading_independent_set_laws_from_numbered_prism_measurements import (
    MeasuredIndependentSetReference, PrismConflictLaw, UnitHardCore, draw_numbered_independent_set,
)
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def scramble(observations, seed):
    ordered = [(set(names), value) for names, value in observations]
    rng = Random(seed)
    for _ in range(5*len(ordered)):
        i, j = rng.sample(range(len(ordered)), 2)
        a, b = ordered[i]
        c, d = ordered[j]
        ordered[i] = a ^ c, b ^ d
    rng.shuffle(ordered)
    return tuple((tuple(sorted(sites)), value) for sites, value in ordered)


def mirrored(job):
    old = len(job.prism)
    def opposite(pair):
        local = tuple((v-old) % 12 for v in pair)
        shift = {(3,4):5, (8,9):-5}.get(local, 0)
        return tuple(v+shift for v in pair)
    return replace(job, features=tuple(map(opposite, job.features)))


def stream_digest(rows):
    digest = sha256()
    pack = Struct("<iii").pack
    for row in rows:
        digest.update(pack(*row))
    return digest.hexdigest()


def force_positive_temperature_draw(blind):
    """Follow the real uniform-sector branch at an error tolerance below its calibrated envelope."""
    model, fiber = blind.model, blind.fiber
    ground = model.fill(set(),Random(13773))
    other = ground ^ 1
    assert model.law.energy(ground) == model.floor < model.law.energy(other)
    class UniformProposal(Random):
        def __init__(self):
            super().__init__(4729)
            self.branches = []
        def randrange(self, stop):
            self.branches.append(stop)
            return stop-1 if len(self.branches) == 1 else 0
        def getrandbits(self, k):
            if len(self.branches) == 1 and k == model.law.N:
                return other
            return super().getrandbits(k)
    tape = UniformProposal()
    word = blind.draw(tape, blind.tail_envelope/model.constant)
    ref = fiber.reference
    read = sum((((word & ref.bundles[v]).bit_count()%2) ^ ref.gauge[v]) << i for i,v in enumerate(ref.nodes))
    gap = model.law.energy(other) - model.floor
    assert read == other and len(tape.branches) == 2 and tape.branches[1] == model.law.q.denominator**(gap-1)
    return gap


def small(decorated, *, repeat_score=True):
    jobs = [compile_independent_sets(graph, 0, 4) for graph in (nx.star_graph(3), nx.path_graph(4))]
    rich, _ = triangle_rich_cubic(jobs[0].prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=317701+int(decorated))
    pins = physical_pins(case, case.frame(0, Random(392717)))
    reader = NumberedFewFieldSAT(case.native.printed)
    repeats = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeats
    found_shores, outputs, repairs = [], [], []
    digest = stream_digest(case.native.printed)
    for i, (job, total, marginals) in enumerate(zip(
            (jobs[0], mirrored(jobs[1])), (9,8), ((1,4,4,4), (2,2,3,3)), strict=True)):
        checks = job.physical(case)
        obs = scramble(checks, 234751+i)
        blind = MeasuredIndependentSetReference(reader, pins, obs, weight=weight)
        oracle = EnumeratedFeatureReference(reader, pins, checks, weight=weight)
        model = blind.model
        assert nx.is_isomorphic(model.graph, job.graph)
        assert max(len(s) for s,_ in obs) > 120
        assert model.floor == oracle.floor and model.constant*total == oracle.g
        assert model.constant == job.ground_factor and model.activity == (1,)*4
        assert {old for _,old,_ in oracle.minima.grounds} == {model.old}
        found_shores.append(model.old)
        phase_counts = {}
        for phase, _, count in oracle.minima.grounds:
            key = oracle.minima.phases[phase]
            phase_counts[key] = phase_counts.get(key, 0)+count
        collected = Counter()
        for bits in product((0,1), repeat=model.size):
            values = tuple(m if b else 1^m for b, m in zip(bits, model.occupied, strict=True))
            sectors = tuple(model.sector(ids, values) for _, ids in model.blocks)
            allowed = not any(bits[u] and bits[v] for u,v in model.graph.edges)
            assert phase_counts.get(sectors, 0) == (model.constant if allowed else 0)
            if allowed:
                collected.update(v for v,b in enumerate(bits) if b)
        assert sorted(collected.values()) == list(marginals)
        gap = force_positive_temperature_draw(blind)
        for v in range(model.size):
            lo, hi = blind.hard_core.probability(blind.hard_core.full, v, Fraction(1, 2**20))
            assert lo <= Fraction(collected[v], total) <= hi
            assert hi-lo <= Fraction(1, 2**20)
        named = blind.draw(Random(277543+i), Fraction(1, 8192))
        loss, word = reader.native.complete(named)
        assert literal_loss(case.native.printed, word, set(word)) == loss
        assert all(word[v] == b for v,b in pins.items())
        assert all(sum(word[v] for v in s)%2 == b for s,b in checks+obs)
        selected = read_vertices(job.decoder(case), word)
        assert not any(u in selected and v in selected for u,v in job.graph.edges)
        incumbent = MeasuredNativeRepair(reader,pins,obs)
        base = incumbent.repair().word
        repair_loss, repair_word = reader.native.complete(base)
        assert literal_loss(case.native.printed,repair_word,set(repair_word)) == repair_loss
        assert all(sum(repair_word[v] for v in s)%2 == b for s,b in obs)
        outputs.append(word)
        repairs.append(repair_word)
        print("raw", decorated, sorted(model.graph.edges), "occupied signs", model.occupied,
              "shore", model.old, "floor, baseline/total grounds, forced genuine tail gap",
              model.floor, model.constant, oracle.g, gap,
              "marginal numerators", sorted(collected.values()), "basis rank/max support",
              len(blind.fiber.logical), max(len(s) for s,_ in obs),
              "clauses/hash", len(case.native.printed), digest, "selected, recovered/repair costs", sorted(selected),
              loss, repair_loss, "repair set", sorted(read_vertices(job.decoder(case),repair_word)), flush=True)
    assert found_shores[0]^found_shores[1] == (1 << len(jobs[0].prism))-1
    # Flip one complementary root readout on the same support. The conflicts and shore stay fixed.
    base = jobs[0]
    switched = replace(base, checks=tuple((s, b^int(5 in s)) for s,b in base.checks))
    normal, changed = base.physical(case), switched.physical(case)
    assert [s for s,_ in normal] == [s for s,_ in changed] and normal != changed
    mixed = scramble(changed, 954801)
    ref = reader.condition(reader.read_pins(pins), weight)
    fiber = NamedParityFiber(reader.native, ref, mixed)
    hostile = PrismConflictLaw(ref.spins, fiber.columns, fiber.target)
    assert nx.is_isomorphic(hostile.graph, base.graph) and hostile.old == found_shores[0]
    assert sorted(hostile.activity) == [1,1,1,4] and hostile.constant*2 == base.ground_factor
    old = EnumeratedFeatureReference(reader,pins,changed,weight=weight)
    assert old.g == hostile.constant*21 and old.floor == hostile.floor
    try:
        UnitHardCore(hostile.graph, hostile.activity)
    except ValueError as unable:
        assert "unit-activity degree-five" in str(unable)
    else:
        raise AssertionError("unchanged conflict support hid a weight-four vertex")
    # The public ordinary entry accepts only received inputs, including a temperature for the packed test.
    value, native_word = draw_numbered_independent_set(case.native.printed, pins, obs, Random(277544),
                                                       Fraction(1,8192), weight=weight)
    assert native_word == outputs[1] and literal_loss(case.native.printed,native_word,set(native_word)) == value
    print("same signed support changes weight", decorated, hostile.activity, hostile.constant, old.g,
          "public complete-word loss", value, flush=True)
    if repeat_score:
        p, names, rows, costs = checked_repeated_words(reader.native, reader.fibers.pinned, repeats, outputs)
        rp,rn,rr,repair_costs = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,repairs)
        assert (rp,rn,rr) == (p,names,rows)
        print("registered", decorated, p, names, rows, costs, "repair", repair_costs,
              "strict cutoff", Fraction(45*p,16), flush=True)


def wide_graph(side):
    graph = nx.grid_2d_graph(side, side)
    graph.add_edge((0,0), (1,1))
    return nx.convert_node_labels_to_integers(graph, ordering="sorted")


def wide_raw(decorated):
    source = wide_graph(3)
    job = compile_independent_sets(source, 0)
    rich, _ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=911123+int(decorated))
    reader = NumberedFewFieldSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(381915)))
    obs = scramble(job.physical(case), 581378)
    repeat = 2*len(rich)+31
    weight = grid_weight(COLD_CELL)**repeat
    blind = MeasuredIndependentSetReference(reader, pins, obs, weight=weight)
    m = blind.model
    assert m.size == 9 and max(d for _,d in m.graph.degree) == 5
    assert m.activity == (1,)*9 and nx.is_isomorphic(m.graph, source)
    assert m.constant == job.ground_factor
    named = blind.draw(Random(811264), Fraction(1, 16384))
    loss, word = reader.native.complete(named)
    assert literal_loss(case.native.printed, word, set(word)) == loss
    assert all(word[v] == b for v,b in pins.items())
    assert all(sum(word[v] for v in s)%2 == b for s,b in obs)
    selected = read_vertices(job.decoder(case), word)
    assert all(u not in selected or v not in selected for u,v in source.edges)
    # Exact nine-vertex projected marginal independent of the old 2^n endpoint enumeration.
    sets = [x for x in range(1<<m.size) if not any((x>>u)&(x>>v)&1 for u,v in m.graph.edges)]
    for v in m.graph:
        lo, hi = blind.hard_core.probability(blind.hard_core.full, v, Fraction(1, 65536))
        assert lo <= Fraction(sum((x>>v)&1 for x in sets),len(sets)) <= hi
    print("larger raw", decorated, len(case.native.printed), stream_digest(case.native.printed),
          "actual received width-three grid plus diagonal/degree", m.size, len(m.graph.edges), 5,
          "unrestricted phase/old pairs", 1 << (m.size+len(job.prism)),
          "independent sets, selections, complete loss", len(sets), sorted(selected), loss,
          "single-layer data, registered exponent", repeat, "work", dict(blind.hard_core.stats), flush=True)


def wide_typed(side):
    graph = wide_graph(side)
    job = compile_independent_sets(graph, 0)
    h, edges = len(job.prism), tuple(job.prism.edges())
    n = h+12*len(edges)
    columns = [0]*n
    target = 0
    for j,(s,b) in enumerate(scramble(job.checks, 319377)):
        for f in s:
            for v in job.features[f]:
                columns[v] ^= 1 << j
        target |= b << j
    model = PrismConflictLaw(SimpleNamespace(n=h,field=0,ends=edges),columns,target)
    assert model.constant == job.ground_factor and model.activity == (1,)*len(graph)
    assert nx.is_isomorphic(model.graph, graph)
    hard = UnitHardCore(model.graph,model.activity)
    rng = Random(108627)
    chosen = hard.draw(rng, Fraction(1, 1024*model.size))
    logical = model.fill(chosen,rng)
    assert logical & ((1<<h)-1) == model.old and logical.bit_length() <= n
    for feats,b in job.checks:
        assert sum((logical>>v)&1 for f in feats for v in job.features[f])%2 == b
    decoded = {i for i,(f,b) in enumerate(job.decoding) if sum((logical>>v)&1 for v in job.features[f])%2 ^ b}
    assert len(chosen) == len(decoded) and all(u not in decoded or v not in decoded for u,v in graph.edges)
    print("typed logical only", side, "vertices/edges/max degree", len(graph), len(graph.edges), 5,
          "old sites", h, "original projected phase/old log2 work", len(graph)+h,
          "underlying grid width", side, "draw size", len(chosen), "work", dict(hard.stats), flush=True)


if __name__ == "__main__":
    for mode in sys.argv[1:] or ("bare","decorated","wide-bare","wide-decorated","typed"):
        if mode == "typed":
            wide_typed(12)
        elif mode in ("wide-bare","wide-decorated"):
            wide_raw(mode == "wide-decorated")
        elif mode in ("bare","decorated"):
            small(mode == "decorated")
        else:
            raise ValueError(mode)
