"""Interface classification, closed grid sums and literal physical checks after block contraction."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import AffineParityPath
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_affine_xor_path_evidence import direct_loss, evidence_rows, image_cases, satisfies
from check_passive_packet_sample import components
from check_physical_gate_graph import body_fixture
from check_short_support_physical_parity_tables import accepts, grid_with_pairs
from check_two_layers_of_path_observations import equal, layers_for_rows, lift
from disjoint_xor_parity_blocks import host_bound
from physical_xor_parent_law import ParentStage
from sampling_physical_parity_block_connectors import ConnectedParityBlocks, from_connector_clauses, slice_minima
from xor_output_parity_path import ParityPath, ParityStage


def signatures():
    gaps, ties, constant = Counter(), Counter(), Counter()
    for mask in range(1, 256):
        patterns = [p for i, p in enumerate(product((0, 1), repeat=3)) if mask >> i & 1]
        m0, m1 = slice_minima(patterns)
        if None in (m0, m1):
            gaps["forced"] += 1
            continue
        gaps[m1-m0] += 1
        hist = [Counter(sum(p) for p in patterns if p[0] == x) for x in (0, 1)]
        if m0 == m1:
            limit = F(hist[1][m1], hist[0][m0])
            ties[limit] += 1
            if all(hist[1][k] == limit*hist[0][k] for k in range(4)):
                constant[limit] += 1
        for r in (F(1, 16), F(1, 257), F(1, 2**89)):
            z0, z1 = (sum(r**weight*number for weight, number in h.items()) for h in hist)
            if m0 == m1:
                assert F(1, 4) <= z1/z0 <= 4
            else:
                odds = z1/z0 if m1 > m0 else z0/z1
                assert odds <= 4*r**abs(m1-m0)
    assert gaps == {"forced": 30, -1: 8, 0: 54, 1: 101, 2: 54, 3: 8}
    assert ties == {F(1, 2): 16, F(1): 36, F(2): 2}
    assert constant == {F(1, 2): 1, F(1): 8, F(2): 1}
    return dict(gaps), dict(ties), dict(constant)


def grid_conditions(side, marked):
    k, tables = grid_with_pairs(side, marked)
    local = [((x, a, b), 110) for (a, b, x), _ in tables[-marked:]]
    return k, local, tables[:-marked]


def grid_sums():
    checks = 0
    for h in (1, 2, 4):
        k, blocks, core = grid_conditions(2, h)
        hist = Counter(w.bit_count() for w in range(1 << k) if accepts(core, w) and accepts(blocks, w))
        assert min(hist) == h
        for r in (F(1, 5), F(1, 2**89)):
            direct = sum(n*r**s for s, n in hist.items())
            factor = 2*r+r*r
            summed = sum(r**x.bit_count()*prod(2*r if x >> i & 1 else factor for i in range(h))
                         for x in range(1 << (k-2*h)) if accepts(core, x))
            assert summed == direct
            assert r*(2*r)/factor == 2*r/(2+r) < r
            checks += 1
    assert host_bound(3, 1)+F(2, 256) < F(1, 8)
    assert F(360, 2**96)+F(3024, 700*1024)+F(9, 256) < F(1, 8)
    return checks


def hard_matching_distance():
    formulas = candidates = 0
    assert slice_minima(((0, 0), (1, 1))) == (0, 2)
    for clauses in image_cases():
        t = len(clauses)
        triples, checks, pairs = layers_for_rows(7*t, evidence_rows(clauses))
        weights = []
        # Each equal triple of connectors supplies a single freely enumerated logical bit.
        for z in range(1 << (7*t)):
            complete = lift(z)
            if satisfies(checks, complete):
                assert equal(complete, triples) and equal(complete, pairs)
                weights.append(sum(bool(complete & pair) for pair in pairs))
            candidates += 1
        old = sorted({abs(lit) for row in clauses for lit in row})
        optimum = min(direct_loss(clauses, dict(zip(old, bits))) for bits in product((0, 1), repeat=len(old)))
        assert min(weights) == 9*t+12*optimum
        formulas += 1
    return formulas, candidates


def printed_host():
    k = 6
    rows, _, parents = body_fixture(k+1, [(e, e+1) for e in range(k) for _ in range(24)], None, 1, 1, 5529)
    names = list(zip(parents[1:], parents[:-1]))
    blocks = [((names[0], names[2], names[4]), 110), ((names[1], names[3], names[5]), 110)]
    target = from_connector_clauses(rows, 2, 17, blocks, [((names[0], names[1]), 7)])
    path, st = target.path, target.path.local.stage
    for i, v in path.vertex.items():
        assert set(x for x in path.ports[v] if x < path.physical_count) == st.zones[i]
        assert len(path.ports[v]-st.zones[i]) == 1
    assert all(sum(u >= path.physical_count for u in path.ports[v]) <= 2 for v in range(path.physical_count))
    checks = 0
    for b in (0, 1):
        odds = path.odd_odds(b)
        for word in (0, 1, 2):
            predicted = path.reference(b)*prod(r for i, r in enumerate(odds) if word >> i & 1)
            assert predicted == path.fixed(word).reference(b)
            checks += 1
    return len(path.ports), checks


def physical_products(raw):
    fixed = AffineParityPath(raw, [])
    tests = [([((0, 1, 2), 110)], [((0,), 3)]),
             ([((0, 2), 14)], [((0, 1), 7)]),
             ([((0, 2), 9)], [((1, 0), 14)])]
    checks = 0
    for blocks, core in tests:
        target = ConnectedParityBlocks(raw, blocks, core)
        path = target.path
        for b in (0, 1):
            gas = path.gas(b, target.cap)
            for word in range(1 << path.width):
                flips = {path.vertex[i] for i in path.free if (word ^ path.baseline) >> i & 1}
                for support in ((), (1,), (27,), (84,), (1, 84)):
                    phys = frozenset(support)
                    groups = components(path.ports, flips | phys)
                    got = path.reference(b)*prod(gas.activity(group) for group in groups)
                    expected = 0
                    for z in range(8):
                        exposed = sum(((z >> e) & 1) << i for i, e in enumerate(target.connector_edges))
                        if exposed == word and accepts(blocks, z) and accepts(core, z):
                            full = fixed.stage_at(7, z)
                            expected += full.reference(b)*full.activity(b, phys)
                    assert got == expected*path.unary_weight(word, target.cap)
                    checks += 1
    return checks


def decoded(body, stage, bits, colors):
    p = tuple(bits[i] for i in body.parent_ids)
    tau = tuple(bits[i] for i in body.selector_ids)
    work = tuple(tuple(bits[v] for v in group) for group in body.work_ids)
    z = sum((sum(work[g][0] for g in gs) % 2) << i for i, gs in enumerate(stage.edge_groups))
    return z, p, (tau, work, colors)


def microscopic():
    body, rows, chunks = scattered()
    masses = literal_syndrome_masses(body, rows, chunks)
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    products = physical_products(raw)
    blocks, core = [((0, 1, 2), 110)], [((0,), 3)]
    target = ConnectedParityBlocks(raw, blocks, core)
    total = sum(m for z, m in enumerate(masses) if accepts(blocks, z))
    for val, (lo, hi) in ((total, target.count_interval(F(1, 4))),
                          (F(total, sum(masses)), target.observation_probability(F(1, 4)))):
        assert lo <= val <= hi <= F(5, 4)*lo
    bits, colors = target.prepare_sampler()(Random(175))
    source, parents, _ = decoded(body, raw.stage, bits, colors)
    assert accepts(blocks, source) and set(bits) == {abs(v) for row in rows for v in row}
    assert len(colors) == len(rows)*(body.stage.base.spacer+1) and set(colors) <= {0, 1, 2}
    for z in range(8):
        changed = dict(bits)
        for e, gs in enumerate(raw.stage.edge_groups):
            changed[body.work_ids[gs[0]][0]] ^= (source ^ z) >> e & 1
        value = literal_weight(rows, raw.stage.base, changed, colors) if accepts(blocks, z) else 0
        recovered, _, completion = decoded(body, raw.stage, changed, colors)
        assert recovered == z
        lo, hi = target.atom_probability(parents, completion, F(1, 4))
        assert lo <= F(value, total) <= hi <= F(5, 4)*lo
    impossible = ConnectedParityBlocks(raw, [((0, 1), 8)], [((0,), 1)])
    assert impossible.count_interval(F(1, 5)) == (0, 0)
    return products, 2, 1, 8


def pinned_nonplanar_draw():
    k, blocks, core = grid_conditions(2, 4)
    body, rows, _ = scattered(87901, k)
    # All physical parents are free. Pin the logical core to expose extensive private degeneracy.
    body = replace(body, stage=ParentStage(body.stage.base, body.stage.reads, k+1, {}))
    pins = {(i, i+1): 0 for i in range(k-8)}
    raw = ParityPath(body, ParityStage(body.stage, pins, 2))
    target = ConnectedParityBlocks(raw, blocks, core)
    assert target.weight == 0 and len(target.path.pins) == k-8
    bits, colors = target.prepare_sampler()(Random(517))
    word, p, completion = decoded(body, raw.stage, bits, colors)
    assert accepts(core, word) and accepts(blocks, word) and word.bit_count() >= 4
    assert set(bits) == {abs(v) for row in rows for v in row} and len(colors) == len(rows)*4
    assert target.path.local.stage.atom_weight(p, completion) == literal_weight(rows, raw.stage.base, bits, colors) > 0
    return k, len(bits), len(colors)


if __name__ == "__main__":
    print("Ternary gap counts, limiting tied odds and constant tied odds:", signatures(), flush=True)
    print("Exhaustive nonplanar closed counts:", grid_sums(), flush=True)
    print("Equality-block repair parameters, formulas and candidates:", hard_matching_distance(), flush=True)
    print("Printed two-triple host and connector masses:", printed_host(), flush=True)
    print("Marked physical sums, relative counts, complete draws and atoms:", microscopic(), flush=True)
    print("Core-pinned nonplanar physical edges, free-parent draw bits and colors:", pinned_nonplanar_draw())
