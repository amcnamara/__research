"""Grid and torus joins, marked face components and raw physical checks for the face sampler."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_passive_packet_sample import components
from check_physical_gate_graph import body_fixture, holds
from check_physical_parity_block_connectors import decoded
from interior_selector_marginal import IDENTITY, bridge, mul, private, trace_chain
from physical_xor_parent_law import ParentStage
from sampling_neutral_grid_faces import FacePath, from_grid_face_clauses, square_grid
from xor_output_parity_path import ParityPath, ParityStage


def boundary(edges, word):
    result = 0
    for e, (a, b) in enumerate(edges):
        if word >> e & 1:
            result ^= (1 << a) | (1 << b)
    return result


def grid_controls():
    charts = words = 0
    for rows, cols, wrap in ((1, 3, False), (2, 2, False), (2, 3, False), (3, 3, False), (3, 3, True)):
        edges, _, faces, long = square_grid(rows, cols, (), periodic=wrap)
        kernels = [0]
        for face in faces:
            kernels += [word ^ face for word in kernels]
        assert len(set(kernels)) == len(kernels) == 1 << (len(edges)-rows*cols+1)
        assert all(boundary(edges, w) == 0 for w in kernels)
        assert all(face.bit_count() == 4 for face in faces[:len(faces)-long])
        buckets = defaultdict(set)
        for w in range(1 << len(edges)):
            buckets[boundary(edges, w)].add(w)
        for demand, expected in buckets.items():
            odd = {divmod(j, cols) for j in range(rows*cols) if demand >> j & 1}
            _, anchor, _, _ = square_grid(rows, cols, odd, periodic=wrap)
            assert {anchor ^ code for code in kernels} == expected
            charts += 1
            words += len(expected)
    return charts, words


def independent_edge_rejection(rng):
    checks = 0
    for rows, cols in ((2, 2), (2, 3), (3, 3)):
        edges, _, _, _ = square_grid(rows, cols, ())
        for _ in range(5):
            biases = [F(rng.randint(19, 21), 40) for _ in edges]
            counts = defaultdict(F)
            for word in range(1 << len(edges)):
                counts[boundary(edges, word)] += prod(p if word >> e & 1 else 1-p for e, p in enumerate(biases))
            assert max(counts.values()) <= F(21, 40)**((rows*cols+1)//2)
            checks += len(counts)
    return checks


def printed():
    edges, _, _, _ = square_grid(2, 2, ())
    k = 2*len(edges)
    rows, _, parents = body_fixture(k+1, [(j, j+1) for j in range(k) for _ in range(24)], None, 1, 1, 86421)
    pairs = [((parents[j], parents[j+1]), (parents[j+5], parents[j+4])) for j in range(4)]
    path = from_grid_face_clauses(rows, 2, 17, 2, 2, {(0, 0), (1, 1)}, pairs)
    st = path.local.stage
    assert len(path.zones) == 1 and path.zones[0] == frozenset().union(*st.zones[:k])
    assert all(path.read[v] == ({0} if v in path.zones[0] else set()) for v in range(len(path.read)))
    chosen = sorted(path.zones[0])[::max(1, len(path.zones[0])//12)]
    for v in chosen:
        assert path.zones[0]-{v} <= path.neighbors(v)
        assert st.port(v) <= path.neighbors(v)
    assert F(1, 64)+F(16, 320) < F(1, 8)
    for b in (0, 1):
        assert path.fixed(path.raw_word(0)).reference(b) == path.fixed(path.raw_word(1)).reference(b)
    return len(rows), len(path.read), len(path.zones[0]), len(chosen)


def plus(left, right):
    return [[a+b for a, b in zip(x, y)] for x, y in zip(left, right)]


def grouped_native_masses(body, clauses, words):
    """Contract each consecutive literal group into matrices at its raw output, retaining all colors."""
    st, ring = body.stage, body.stage.base
    assert len(st.pins) == st.count and ring.n == 1
    parents = {body.parent_ids[j]: b for j, b in st.pins.items()}
    matrices = {(b, probe, change): mul(private(b, probe), [[v//3 for v in row] for row in bridge(ring.spacer, change)])
                for b, probe, change in product((0, 1), repeat=3)}
    positions = [[] for _ in ring.groups]
    for j, (g, _) in enumerate(ring.letters):
        positions[g].append(j)
    assert [g for g, _ in ring.letters] == sorted(g for g, _ in ring.letters)
    result = dict.fromkeys(words, 0)
    k = st.count-1
    for selector in (0, 1):
        fixed = parents | {body.selector_ids[0]: selector}
        fields, tail = [], []
        for g, (ids, at) in enumerate(zip(body.work_ids, positions)):
            totals = [[[0]*3 for _ in range(3)] for _ in range(2)]
            for values in product((0, 1), repeat=len(ids)):
                bits = fixed | dict(zip(ids, values))
                mat = IDENTITY
                for j in at:
                    row = clauses[j]
                    mat = mul(mat, matrices[holds(row, bits), len(row) == 1, int(j == ring.demand_after)])
                out = values[0] if g < 2*k else 0
                totals[out] = plus(totals[out], mat)
            if g < 2*k:
                fields.append(totals)
            else:
                tail.append(totals[0])
        by_edge = []
        for e in range(k):
            a, b = fields[2*e:2*e+2]
            by_edge.append([plus(mul(a[0], b[z]), mul(a[1], b[z ^ 1])) for z in (0, 1)])
        for w in words:
            result[w] += trace_chain([field[w >> i & 1] for i, field in enumerate(by_edge)]+tail)
    return result


def dispersed(rng):
    body, rows, chunks = scattered(940, 4, signed_edge=None)
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    path = FacePath(raw, ((0, 2), (1, 3)), 1, (3,))
    masses = literal_syndrome_masses(body, rows, chunks)
    counts = draws = atoms = 0
    for pins in ({}, {0: 0}, {0: 1}):
        valid = [path.raw_word(j) for j in (0, 1) if not pins or j == pins[0]]
        total = sum(masses[w] for w in valid)
        for val, (lo, hi) in ((total, path.count_interval(F(1, 5), pins)),
                              (F(total, sum(masses)), path.observation_probability(F(1, 5), pins))):
            assert lo <= val <= hi <= F(6, 5)*lo
            counts += 1
        bits, colors = path.prepare_sampler(pins)(rng)
        w, p, _ = decoded(body, raw.stage, bits, colors)
        assert w in valid and set(bits) == {abs(x) for row in rows for x in row}
        assert len(colors) == len(rows)*(body.stage.base.spacer+1)
        for other in range(16):
            changed = dict(bits)
            for e, gs in enumerate(raw.stage.edge_groups):
                changed[body.work_ids[gs[0]][0]] ^= (w ^ other) >> e & 1
            _, _, completion = decoded(body, raw.stage, changed, colors)
            lo, hi = path.atom_probability(p, completion, F(1, 5), pins)
            mass = literal_weight(rows, raw.stage.base, changed, colors) if other in valid else 0
            assert lo <= F(mass, total) <= hi <= F(6, 5)*lo
            atoms += 1
        draws += 1
    winding_counts = winding_draws = 0
    for long in (1, 2):
        winding = FacePath(raw, path.pairs, 0, (1, 2), long)
        total = sum(masses[winding.raw_word(j)] for j in range(4))
        lo, hi = winding.count_interval(F(1, 5))
        assert lo <= total <= hi <= F(6, 5)*lo and len(list(winding.charts({}))) == 2 << long
        winding_counts += 1
        if long == 2:
            bits, colors = winding.prepare_sampler()(rng)
            w, p, full = decoded(body, raw.stage, bits, colors)
            assert winding.coordinates(w) is not None
            lo, hi = winding.atom_probability(p, full, F(1, 5))
            assert lo <= F(literal_weight(rows, raw.stage.base, bits, colors), total) <= hi <= F(6, 5)*lo
            winding_draws += 1
    return counts, draws, atoms, winding_counts, winding_draws


def actual_grid(rng):
    edges, origin, faces, _ = square_grid(2, 3, {(r, c) for r in range(2) for c in range(3)})
    k = 2*len(edges)
    body, clauses, _ = scattered(41021, k, signed_edge=None, grouped=True)
    st = body.stage
    body = replace(body, stage=ParentStage(st.base, st.reads, st.count, {i: i % 2 for i in range(st.count)}))
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    path = FacePath(raw, tuple((2*i, 2*i+1) for i in range(len(edges))), origin, faces)
    literal = grouped_native_masses(body, clauses, [path.raw_word(j) for j in range(4)])
    assert len(set(literal.values())) > 1
    checks = draws = marked = births = 0
    for pins in ({}, {0: 0}, {0: 1}, {0: 1, 1: 0}):
        subset = [c for c in range(4) if all(c >> j & 1 == b for j, b in pins.items())]
        total = sum(literal[path.raw_word(c)] for c in subset)
        lo, hi = path.count_interval(F(1, 8), pins)
        assert lo <= total <= hi <= F(9, 8)*lo
        checks += 1
    # Find two occupied spacers with independent face read sets, separated in the literal host.
    u, v = next((u, v) for u in range(1, len(path.read)) if path.read[u] == {0}
                for v in range(1, len(path.read)) if path.read[v] == {1} and v not in path.neighbors(u))
    for chart in path.charts({}):
        for support in ((), (u,), (v,), (u, v), (u, v, 0)):
            marks = frozenset(support)
            joined = components(path.ports, marks)
            got = chart.reference*prod(chart.activity(part) for part in joined)
            expected = sum(path.fixed(w).reference(chart.phase)*path.fixed(w).activity(chart.phase, marks) for w in literal)
            assert got == expected
            marked += 1
        for site in (u, v):
            observed = set()
            for _ in range(48):
                flags = chart.trial(frozenset({site}), rng)
                if flags is not None:
                    births += 1
                    observed.add(flags)
            assert observed == {0, 1 << next(iter(path.read[site]))}
        all_faces = set()
        for _ in range(24):
            all_faces.add(chart.complete_faces((frozenset({u}), frozenset({v})), rng))
        assert all_faces == set(range(4))
    bits, colors = path.prepare_sampler()(rng)
    w, p, full = decoded(body, raw.stage, bits, colors)
    assert w in literal and set(bits) == {abs(x) for row in clauses for x in row}
    mass = literal_weight(clauses, raw.stage.base, bits, colors)
    lo, hi = path.atom_probability(p, full, F(1, 8))
    assert lo <= F(mass, sum(literal.values())) <= hi <= F(9, 8)*lo
    draws += 1
    return len(literal), checks, marked, births, draws, len(bits), len(colors)


if __name__ == "__main__":
    print("Rectangular and toroidal demands and logical joins:", grid_controls(), flush=True)
    print("Independent edge proposals at all demands:", independent_edge_rejection(Random(6732)), flush=True)
    print("Printed rows, host sites, face zone and sampled neighborhoods:", printed(), flush=True)
    print("Dispersed intervals, draws and atoms; winding enclosures and four-label draw:",
          dispersed(Random(7714)), flush=True)
    print("Literal grid sectors, intervals, marked products, births, full draws, bits and colors:",
          actual_grid(Random(33712)), flush=True)
