"""Independent transfer, marked supports, native counts and physical draws for exclusion evidence."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_passive_packet_sample import components
from check_physical_gate_graph import body_fixture
from sampling_zero_valid_physical_parity_tables import ObservedParityPath, from_exclusion_cycle, marked_cycle_mass
from xor_output_parity_path import ParityPath, ParityStage, parity_suffix


def transfer_controls(rng):
    cases = 0
    for k in (2, 4, 6, 8):
        for _ in range(12):
            fields = [(rng.randrange(1, 13), rng.randrange(1, 13)) for _ in range(k)]
            cycle = rng.sample(range(k), k)
            for pins in ({}, {cycle[0]: 1}, {cycle[-1]: 1, cycle[1]: 0}, dict.fromkeys(cycle[:2], 1)):
                expected = 0
                for bits in product((0, 1), repeat=k):
                    if any(bits[e] != bit for e, bit in pins.items()):
                        continue
                    if any(bits[e] and bits[cycle[(i+1) % k]] for i, e in enumerate(cycle)):
                        continue
                    expected += prod(fields[i][b] for i, b in enumerate(bits))
                assert expected == marked_cycle_mass(fields, cycle, pins)
                cases += 1
    return cases


def sequential_rejection_checks(rng):
    checks = 0
    for k in (4, 6, 8, 10):
        for _ in range(8):
            probabilities = [F(rng.randrange(1, 10), 10) for _ in range(k)]
            floor = min(min(p, 1-p) for p in probabilities)
            cycle = rng.sample(range(k), k)
            joint = marked_cycle_mass([(1-p, p) for p in probabilities], cycle)
            for start in (0, 1):
                incoming = prod(1-probabilities[cycle[j]]*probabilities[cycle[(j+1) % k]]
                                for j in range(start, k, 2))
                assert joint/incoming <= (1-floor**4)**(k//4)
                checks += 1
    return checks


def printed_host(rng):
    k = 6
    edges = [(j, j+1) for j in range(k) for _ in range(24)]
    rows, _, parents = body_fixture(k+1, edges, None, 1, 1, 9027)
    literal = list(zip(parents, parents[1:]))
    order = [4, 1, 5, 2, 0, 3]
    named = [literal[i] for i in order]
    path = from_exclusion_cycle(rows, 2, 17, named)
    stage = path.local.stage
    for e in path.free:
        v = path.vertex[e]
        physical = frozenset(i for i in path.ports[v] if i < path.physical_count)
        assert physical == stage.zones[e]
        assert all(v in path.ports[i] for i in physical)
        assert len(path.ports[v]-physical) == 2
    for v in range(path.physical_count):
        extras = {e for e, site in path.vertex.items() if site in path.ports[v]}
        assert extras == {e for e in stage.at[v] if e < k}
        assert len(extras) <= 2
    # Actual physical edge weights with opened spacer endpoints and pinned intervals.
    base = stage.base
    checks = 0
    cycle = tuple(scope[0] for scope, _ in path.tables)
    for _ in range(8):
        phase = rng.randrange(2)
        defect = rng.randrange(base.n)
        opened = frozenset(rng.sample(range(len(base.letters)), 3))
        tau, _ = base.objects(phase, frozenset({defect}))
        colors = {i: rng.randrange(3) for j in opened for i in (j, (j+1) % len(base.letters))}
        h = {j: rng.randrange(2) for j in range(stage.count)}
        fields = [parity_suffix(stage.pairs(i, stage.tables(i, tau, h, colors, opened)))[0] for i in range(k)]
        pins = {cycle[rng.randrange(k)]: rng.randrange(2)}
        contracted = marked_cycle_mass(fields, cycle, pins)
        direct = sum(prod(fields[j][(w >> j) & 1] for j in range(k))
                     for w in range(1 << k) if path.accepts(w)
                     and all((w >> e) & 1 == b for e, b in pins.items()))
        assert contracted == direct
        checks += 1
    rate = F(120, 2**96) + F(1008, 700*1024)
    assert rate+F(9, 2**89) < F(1, 8)
    assert F(1, 64)+F(2, 2**89) < F(1, 8)
    return len(path.ports), checks


def microscopic_controls(rng):
    body, flat, chunks = scattered()
    literal = literal_syndrome_masses(body, flat, chunks)
    local = ParityPath(body, ParityStage(body.stage, {}, 2))
    # At the short repetitions of the miniature, a supplied odd-site field makes the same gas dilute.
    tilt = F(1, 2**32)
    tables = [((0, 2), 7), ((2, 1), 7)]
    counts = marks = draws = atom_checks = separated = 0
    for observations in (tables, [((0, 1), 11), ((1, 2, 0), 105)]):
        test = ObservedParityPath(local, observations, tilt)
        for phase in (0, 1):
            gas = test.gas(phase)
            for word in range(8):
                odd = {test.vertex[e] for e in test.free if word & (1 << e)}
                for sites in ((), (1,), (27,), (84,), (1, 84)):
                    phys = frozenset(sites)
                    groups = components(test.ports, odd | phys)
                    actual = test.reference(phase)*prod(gas.activity(c) for c in groups)
                    expected = (test.fixed(word).reference(phase)*tilt**word.bit_count()
                                * test.fixed(word).activity(phase, phys)) if test.accepts(word) else 0
                    assert actual == expected
                    separated += int(len(groups) > 1 and actual > 0)
                    marks += 1
        total = sum(m*tilt**w.bit_count() for w, m in enumerate(literal) if test.accepts(w))
        lo, hi = test.count_interval(F(1, 10))
        assert 0 < lo <= total <= hi <= F(11, 10)*lo
        lo, hi = test.observation_probability(F(1, 10))
        assert lo <= total/sum(literal) <= hi <= F(11, 10)*lo
        counts += 2
    assert separated
    for pin_sites, values in (((), ()), ((0,), (1,)), ((2,), (1,)), ((0, 2), (1, 1))):
        pins = dict(zip(pin_sites, values))
        supplied = {local.stage.scopes[i]: bit for i, bit in pins.items()}
        restricted = ParityPath(body, ParityStage(body.stage, supplied, 2))
        test = ObservedParityPath(restricted, tables, tilt)
        total = sum(m*tilt**w.bit_count() for w, m in enumerate(literal) if test.accepts(w))
        lo, hi = test.count_interval(F(1, 10))
        assert lo <= total <= hi <= F(11, 10)*lo
        counts += 1
        if not total:
            assert test.impossible
            continue
        draw = test.prepare_sampler()
        bits, colors = draw(rng)
        parents = tuple(bits[i] for i in body.parent_ids)
        tau = tuple(bits[i] for i in body.selector_ids)
        source = sum((sum(bits[body.work_ids[g][0]] for g in gs) % 2) << i
                     for i, gs in enumerate(local.stage.edge_groups))
        assert test.accepts(source) and len(colors) == len(flat)*(body.stage.base.spacer+1)
        for other in range(8):
            changes = dict(bits)
            for i, gs in enumerate(local.stage.edge_groups):
                changes[body.work_ids[gs[0]][0]] ^= ((source ^ other) >> i) & 1
            work = tuple(tuple(changes[v] for v in group) for group in body.work_ids)
            probability = literal_weight(flat, body.stage.base, changes, colors)*tilt**other.bit_count()/total
            if not test.accepts(other):
                probability = F(0)
            lo, hi = test.atom_probability(parents, (tau, work, colors), F(1, 10))
            assert lo <= probability <= hi <= F(11, 10)*lo
            atom_checks += 1
        draws += 1
    return counts, marks, separated, draws, atom_checks


if __name__ == "__main__":
    rng = Random(733190)
    print("Exact pinned exclusion-cycle transfers:", transfer_controls(rng), flush=True)
    print("Bounds for rejection between the two matchings:", sequential_rejection_checks(rng), flush=True)
    print("Printed joined host sites and marked six-edge contractions:", printed_host(rng), flush=True)
    print("Physical counts, support products, separated products, full draws and atom scores:",
          microscopic_controls(rng))
