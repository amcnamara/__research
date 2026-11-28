"""Check the full physical source for the first two fixed binary matchings."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_weight, scattered
from check_physical_gate_graph import body_fixture
from disjoint_xor_parity_blocks import DisjointParityStage, from_block_clauses, host_bound
from physical_xor_parent_law import ParentStage
from three_binary_matchings_on_the_path import ALTERNATING, UNIFORM, fixed_round_blocks
from xor_output_parity_path import ParityPath, ParityStage, output_pairs


def printed_control():
    # Name all 24 copies per edge, with dispersed and relabeled private rows.
    k = 8
    copies = [(e, e+1) for e in range(k) for _ in range(24)]
    rows, _, parents = body_fixture(k+1, copies, None, 1, 3, 6887)
    path = list(zip(parents, parents[1:]))
    blocks = [(path[::2], ALTERNATING), (path[1::2], UNIFORM)]
    stage = from_block_clauses(rows, 2, 17, blocks).stage
    assert all(len(edge) == 24 for block in stage.blocks for edge in block)
    assert [len(scope) for scope in stage.scopes[:2]] == [8, 8]
    # Compare the measured local counts with the two original-proof budgets.
    for v in range(len(stage.base.ports)):
        neighbors = stage.port(v) | {v}
        selectors = sum(y < stage.base.n for y in neighbors)
        assert selectors <= 960*16 + 244*4
        assert len(neighbors)-selectors <= 16*(2016*4+2) + max(2016*4, 32*3+1008*4+4)
    assert host_bound(4, 2) < F(97, 1000) < F(1, 8)
    return len(rows), len(stage.base.ports)


def microscopic_controls():
    body, rows, _ = scattered(edge_count=4)
    path = tuple((e, e+1) for e in range(4))
    # Release the fixture's parent pins before generating and scoring.
    source = ParentStage(body.stage.base, body.stage.reads, body.stage.count)
    body = replace(body, stage=source)
    rng = Random(6118)
    marks = draws = intervals = 0
    for patterns in (ALTERNATING, UNIFORM):
        stage = DisjointParityStage(source, [(path, patterns)], copies=2)
        for phase, endpoint in product(range(2), range(3)):
            v = next(i for i, (g, _) in enumerate(stage.base.letters) if g in stage.members[0])
            colors = {v: endpoint, (v+1) % len(stage.base.letters): (endpoint+1) % 3}
            tables = stage.tables(0, (phase,), {p: p % 2 for p in range(5)}, colors, {v})
            groups = [stage.base.groups[g] for g in stage.members[0]]
            pairs = output_pairs(groups, tables)
            direct = sum(prod(w[y] for w, y in zip(pairs, bits))
                         for bits in product(range(2), repeat=8)
                         if tuple(bits[i] ^ bits[i+1] for i in range(0, 8, 2)) in patterns)
            assert stage.block_mass(0, tables) == direct
            marks += 1
        lo, hi = local_interval(stage, F(1, 8))
        pin_bounds = [local_interval(ParityStage(source, dict(zip(path, p)), 2), F(1, 8))
                      for p in patterns]
        assert lo > 0 and hi <= F(9, 8)*lo
        assert lo <= sum(b for _, b in pin_bounds) and sum(a for a, _ in pin_bounds) <= hi
        intervals += 1
        sample = ParityPath(body, stage).prepare_sampler()
        for _ in range(3):
            bits, colors = sample(rng)
            work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
            parents = tuple(bits[v] for v in body.parent_ids)
            selectors = tuple(bits[v] for v in body.selector_ids)
            assert stage.allowed(work)
            assert stage.atom_weight(parents, (selectors, work, colors)) == literal_weight(
                rows, stage.base, bits, colors)
            draws += 1
    return marks, intervals, draws


if __name__ == "__main__":
    source = fixed_round_blocks([(i, i+1) for i in range(36)], 1)
    assert len(source) == 9 and [p for _, p in source] == [ALTERNATING]*3 + [UNIFORM]*6
    print("Dispersed named rows and checked neighborhoods:", printed_control(), flush=True)
    print("Opened coefficients, pinned-sum intervals and full draws with atom checks:", microscopic_controls())
