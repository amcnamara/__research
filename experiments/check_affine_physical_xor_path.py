"""Exact affine character, full flag law and dispersed microscopic path controls."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import (
    AffineParityPath, AffineSystem, flagged_syndromes, fourier_interval, from_affine_clauses, parity, sites,
)
from check_physical_gate_graph import body_fixture, holds
from check_xor_output_parity_path import small
from interior_selector_marginal import A, IDENTITY, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, DispersedRing, Group
from physical_xor_parent_law import DecodedGateBody, ParentStage
from xor_output_parity_path import ParityPath, ParityStage


def systematic(r, d):
    # The final identity fixes these coordinates in the canonical reduced equations.
    columns = [1 << j for j in range(r) for _ in range(d-1)]
    columns += [3 << j for j in range(r-1)]
    columns += [1 << j for j in range(r)]
    rows = [(sum(((col >> j) & 1) << i for i, col in enumerate(columns)), j & 1) for j in range(r)]
    return AffineSystem(len(columns), rows, {})


def algebra(rng):
    checked = calls = sampled = 0
    for width in range(1, 8):
        for _ in range(38):
            rows = [(rng.randrange(1 << width), rng.randrange(2)) for _ in range(rng.randrange(width+2))]
            fixed = {0: rng.randrange(2)} if rng.randrange(2) else {}
            sys = AffineSystem(width, rows, fixed)
            observed = {w & sys.mask for w in range(1 << width)
                        if all((w >> j) & 1 == b for j, b in fixed.items())
                        and all(parity(w & row) == b for row, b in rows)}
            assert observed == set(sys.solutions())
            if not sys.consistent:
                assert fourier_interval(sys, F(2, 3), F(1, 10), None) == (0, 0)
                continue
            exteriors = [[F(rng.randrange(-4, 5), 6) for _ in range(width)] for _ in range(3)]
            def mass(mask, pattern):
                return sum(prob*prod((1+(-1)**(pattern >> j & 1)*means[j])/2 for j in sites(mask))
                           for prob, means in zip((F(1, 7), F(2, 7), F(4, 7)), exteriors))
            def pin_interval(mask, pattern, err):
                nonlocal calls
                calls += 1
                val = mass(mask, pattern)
                return val/(1+err/4), val*(1+err/4)
            exact = sum(mass(sys.mask, w) for w in observed)
            lo, hi = fourier_interval(sys, F(2, 3), F(1, 8), pin_interval)
            assert lo <= exact <= hi <= F(9, 8)*lo
            if sys.rank:
                for _ in range(4):
                    word = flagged_syndromes(sys, exteriors[0], F(2, 3), 1, rng)
                    if word is not None:
                        assert sys.accepts(word)
                        sampled += 1
            checked += 1
    return checked, calls, sampled


def flag_atoms():
    checked = 0
    for matrix in ((5, 10), (7, 14), (13, 6), (9, 10, 12)):
        for bits in product(BITS, repeat=len(matrix)):
            sys = AffineSystem(4, zip(matrix, bits), {})
            for means in ((F(-1, 3), F(2, 5), F(1, 4), F(-1, 6)), (0, F(-1, 2), F(1, 2), 0)):
                got = defaultdict(F)
                for fair in range(16):
                    prob = prod(1-abs(v) if fair >> i & 1 else abs(v) for i, v in enumerate(means))
                    residual = [w for w in sys.solutions()
                                if all(fair >> i & 1 or (w >> i & 1) == (v < 0) for i, v in enumerate(means))]
                    if not residual:
                        continue
                    mult = sum(all(not parity(u & col) for i, col in sys.columns.items() if fair >> i & 1)
                               for u in range(1 << sys.rank))
                    for w in residual:
                        got[w] += prob*F(mult, len(residual))
                for w in sys.solutions():
                    exact = prod((1+(-1)**(w >> i & 1)*v)/2 for i, v in enumerate(means))
                    assert got[w] == (1 << sys.rank)*exact
                    checked += 1
    return checked


def distance_certificate_controls():
    checked = 0
    for rank in range(1,10):
        for copies in range(1,6):
            system = systematic(rank,copies)
            certificate = [sum(1 << bank[j] for bank in system.banks) for j in range(copies)]
            assert system.distance_from_bases(certificate) == copies
            weights = []
            for dual in range(1,1 << rank):
                weight = sum(parity(dual & col) for col in system.columns.values())
                transitions = sum(((dual >> j) ^ (dual >> (j+1))) & 1 for j in range(rank-1))
                assert weight == copies*dual.bit_count()+transitions
                weights.append(weight)
            assert min(weights) == copies+int(rank > 1)
            checked += len(weights)
    triangle = AffineSystem(3,[(5,0),(6,0)],{})
    assert [sum(parity(u & col) for col in triangle.columns.values()) for u in (1,2,3)] == [2]*3
    assert triangle.distance_from_bases([7]) == 1
    for masks in ((1,6),(2,5),(4,3),(3,5)):
        try:
            triangle.distance_from_bases(masks)
        except ValueError:
            continue
        raise AssertionError("accepted column sets that overlap or fail to span")
    return checked


def bank_controls():
    table = []
    for r in (4, 16, 64, 128):
        exponent = 2 if r <= 16 else 3
        d = ((r+1)**exponent-1).bit_length()
        sys = systematic(r, d)
        assert all(len(bank) == d for bank in sys.banks)
        assert sys.distance_from_bases([sum(1 << bank[j] for bank in sys.banks) for j in range(d)]) == d
        # Under independent parity means 1/2, sum the shared columns by two end states.
        state = [F(1), F(0)]
        for j in range(r):
            following = [F(0), F(0)]
            for old, w in enumerate(state):
                for shared in ((0,) if j+1 == r else BITS):
                    p = F(1) if j+1 == r else (1+(-1)**shared*F(1, 2))/2
                    following[shared] += w*p*(1+(-1)**(old ^ shared ^ (j & 1))*F(1, 2)**d)/2
            state = following
        exact = sum(state)
        queries = []
        def pins(mask, word, err):
            q = F(3, 4)**(mask.bit_count()-word.bit_count())*F(1, 4)**word.bit_count()
            queries.append(mask.bit_count())
            return q/(1+err/4), q*(1+err/4)
        lo, hi = fourier_interval(sys, F(1, 2), F(1, 20), pins)
        assert lo <= exact <= hi <= F(21, 20)*lo
        assert ((1-F(1, 2)**d)/(1+F(1, 2)**d))**r >= F(1, 2)
        table.append((r, len(sys.support), len(queries), max(queries)))
    return table


def scattered(seed=19731, edge_count=3, *, signed_edge=2, grouped=False):
    """One selector and two copies per edge; disperse the four gate subgroups."""
    rng = Random(seed)
    k, selector, cursor = edge_count, edge_count+2, edge_count+3
    groups, reads, names, blocks = [], [], [], []
    def add(group, parents, ids, chunks):
        g = len(groups)
        groups.append(group)
        reads.append(parents)
        names.append(ids)
        offset = 0
        for hidden, rows in chunks:
            indexed = [(g, offset+j, row) for j, row in enumerate(rows)]
            rng.shuffle(indexed)
            blocks.append((hidden, indexed))
            offset += len(rows)
    for e in range(k):
        one, rows = small(2, {}, sign=int(e == signed_edge))
        keyed = dict(zip(one.stage.base.letters, rows))
        for old in range(2):
            ids = tuple(range(cursor, cursor+5))
            cursor += 5
            rename = {1: e+1, 2: e+2, 3: selector} | dict(zip(one.work_ids[old], ids))
            local = [tuple(rename[abs(v)]*(1 if v > 0 else -1) for v in keyed[old, s]) for s in range(21)]
            chunks = [(None, local[:1])] + [(ids[j+1], local[1+5*j:6+5*j]) for j in range(4)]
            add(one.stage.base.groups[old], (e, e+1), ids, chunks)
    for i in range(k+1):
        add(Group('parent', (0,), ((),), (0,)), (i,), (), [(None, [(selector, -(i+1))])])
    add(Group('reward', (0,), ((0,), (1,))), (), (cursor,), [(cursor, [(selector, -cursor)])])
    add(Group('probe', (0,), ((),)), (), (), [(None, [(selector,)])])
    if not grouped:
        rng.shuffle(blocks)
    flat = [row for _, chunk in blocks for _, _, row in chunk]
    order = [(g, slot) for _, chunk in blocks for g, slot, _ in chunk]
    ring = DispersedRing(1, groups, order, len(flat)//2, 3, F(2559, 2560), 1)
    stage = ParentStage(ring, reads, k+1, {0: 1, 2: 0})
    body = DecodedGateBody(tuple(range(1, k+2)), (selector,), tuple(names), stage)
    return body, flat, blocks


def literal_syndrome_masses(body, flat, blocks):
    ring = body.stage.base
    native = {(c, probe, shift): mul(private(c, probe), [[n//3 for n in line] for line in bridge(ring.spacer, shift)])
              for c, probe, shift in product(BITS, repeat=3)}
    parts = []
    offset = 0
    for hidden, chunk in blocks:
        rows = [row for _, _, row in chunk]
        outer = sorted({abs(v) for row in rows for v in row}-{hidden})
        matrices = {}
        for values in product(BITS, repeat=len(outer)):
            assignment = dict(zip(outer, values))
            total = [[0]*3 for _ in range(3)]
            for b in ((None,) if hidden is None else BITS):
                assignment[hidden] = b
                partial = IDENTITY
                for j, row in enumerate(rows, offset):
                    partial = mul(partial, native[holds(row, assignment), len(row) == 1, j == ring.demand_after])
                total = [[x+y for x, y in zip(line, other)] for line, other in zip(total, partial)]
            matrices[values] = total
        parts.append((outer, matrices))
        offset += len(rows)
    assert offset == len(flat)
    edges = len(body.parent_ids)-1
    assert all(tuple(body.stage.reads[g]) == (g//2, g//2+1) for g in range(2*edges))
    sums = [0]*(1 << edges)
    outputs = [body.work_ids[g][0] for g in range(2*edges)]
    pinned = {body.parent_ids[j]: b for j, b in body.stage.pins.items()}
    unpinned = [v for v in body.parent_ids if v not in pinned]
    selector, = body.selector_ids
    for free in product(BITS, repeat=len(unpinned)):
        bits = pinned | dict(zip(unpinned, free))
        for y in product(BITS, repeat=len(outputs)):
            word = sum((y[2*j] ^ y[2*j+1]) << j for j in range(edges))
            bits.update(zip(outputs, y))
            for bits[selector] in BITS:
                sums[word] += trace_chain([tab[tuple(bits[v] for v in outer)] for outer, tab in parts])
    return sums


def literal_weight(rows, ring, bits, colors):
    value = 1
    for j, row in enumerate(rows):
        start = j*(ring.spacer+1)
        left, right = colors[start:start+2]
        value *= private(holds(row, bits), len(row) == 1)[left][right]
        for step in range(ring.spacer):
            following = colors[(start+step+2) % len(colors)]
            shift = int(j == ring.demand_after and step == ring.demand_step)
            value *= A+int((right-following-shift) % 3 == 0)
            right = following
    return value


def scattered_controls(rng):
    body, flat, blocks = scattered()
    sums = literal_syndrome_masses(body, flat, blocks)
    local = ParityPath(body, ParityStage(body.stage, {}, 2))
    target = AffineParityPath(local, [(3, 1), (6, 1), (5, 0)])
    assert set(target.system.solutions()) == {2, 5} and sums[2] != sums[5]
    # Two further orientations have identical homogeneous masses in both phases.
    for b in BITS:
        assert target.stage_at(7, 1).reference(b) == target.stage_at(7, 2).reference(b)
    discrepancy = F(sums[2]-sums[1], sums[2]+sums[1])
    assert F(1, 2**55) < discrepancy < F(1, 2**54)
    total = sums[2]+sums[5]
    counts = draws = atom_checks = 0
    for method in ('fourier', 'enumerate', 'distance'):
        lo, hi = target.count_interval(F(1, 5), method)
        assert lo <= total <= hi <= F(6, 5)*lo
        counts += 1
    lo, hi = target.observation_probability(F(1, 5))
    assert lo <= F(total, sum(sums)) <= hi <= F(6, 5)*lo
    for pinned in BITS:
        supplied = ParityPath(body, ParityStage(body.stage, {(1, 2): pinned}, 2))
        target_pin = AffineParityPath(supplied, [(3, 1), (6, 1)])
        assert target_pin.system.rank == 2 and target_pin.system.nullity == 0
        lo, hi = target_pin.count_interval(F(1, 5))
        assert lo <= sums[2 if pinned else 5] <= hi <= F(6, 5)*lo
        counts += 1
    assert not AffineParityPath(supplied, [(2, 0), (2, 1)]).system.consistent
    for method in ('pivots', 'distance', 'enumerate', 'reject'):
        draw = target.prepare_sampler(method)
        for _ in range(2):
            bits, colors = draw(rng)
            assert set(bits) == {abs(v) for row in flat for v in row} and target._word(bits) in (2, 5)
            assert bits[1] == 1 and bits[3] == 0
            assert len(colors) == len(flat)*(body.stage.base.spacer+1)
            draws += 1
        # Price both alternating full atoms at the same microscopic exterior.
        for word in (2, 5):
            for i, groups in enumerate(local.stage.edge_groups):
                v = body.work_ids[groups[0]][0]
                bits[v] ^= ((target._word(bits) ^ word) >> i) & 1
            parents = tuple(bits[v] for v in body.parent_ids)
            work = tuple(tuple(bits[v] for v in gs) for gs in body.work_ids)
            atom = (bits[5],), work, colors
            literal = literal_weight(flat, body.stage.base, bits, colors)
            assert literal == local.stage.atom_weight(parents, atom)
            lo, hi = target.atom_probability(parents, atom, F(1, 5))
            assert lo <= F(literal, total) <= hi <= F(6, 5)*lo
            atom_checks += 1
    return len(sums), counts+1, draws, atom_checks


def printed_controls(rng):
    edges = [(j, j+1) for j in range(3) for _ in range(24)]
    rows, metadata, parents = body_fixture(4, edges, None, 1, 1, 8762)
    path = [(parents[j], parents[j+1]) for j in range(3)]
    target = from_affine_clauses(rows, 2, 17, {}, [([path[0], path[1]], 1), ([path[1], path[2]], 1)],
                                 {parents[0]: 1}, 0)
    body, stage = target.local.body, target.local.stage
    bits = {abs(v): rng.randrange(2) for row in rows for v in row}
    bits[parents[0]] = 1
    colors = tuple(rng.randrange(3) for _ in range(3*len(rows)))
    entries = target.output_entries(range(3), bits, colors)
    occurrences = defaultdict(list)
    for j, row in enumerate(rows):
        for v in row:
            if abs(v) in metadata:
                occurrences[abs(v)].append(j)
    for seq in entries.values():
        for v, p in seq:
            weights = []
            initial = bits[v]
            for bits[v] in BITS:
                weights.append(prod(private(holds(rows[j], bits))[colors[3*j]][colors[3*j+1]]
                                    for j in occurrences[v]))
            assert p == F(weights[1], sum(weights))
            bits[v] = initial
    for word in target.system.solutions():
        for i, group in enumerate(stage.edge_groups):
            bits[body.work_ids[group[0]][0]] ^= ((target._word(bits) ^ word) >> i) & 1
        tau = tuple(bits[v] for v in body.selector_ids)
        work = tuple(tuple(bits[v] for v in gs) for gs in body.work_ids)
        parents_word = tuple(bits[v] for v in body.parent_ids)
        assert target.system.accepts(target._word(bits))
        assert stage.atom_weight(parents_word, (tau, work, colors)) == literal_weight(rows, stage.base, bits, colors)
    return len(rows), len(occurrences)


if __name__ == '__main__':
    rng = Random(891042)
    tested, calls, accepted = algebra(rng)
    print(f'{tested} compatible affine mixtures, {calls} positive pin intervals, {accepted} accepted flag draws.', flush=True)
    print(f'{flag_atoms()} exact fair-flag atom multiplicities.', flush=True)
    print('Dual words checked against constructed bank certificates:', distance_certificate_controls(), flush=True)
    print('Bank controls (rank, edge count, interval queries, largest queried support):', bank_controls(), flush=True)
    print('Dispersed 24-copy controls (literal rows, exact frozen output odds):', printed_controls(rng), flush=True)
    print('Scattered microscopic controls (exact syndrome masses, relative scores, full draws, atom scores):',
          scattered_controls(rng), flush=True)
