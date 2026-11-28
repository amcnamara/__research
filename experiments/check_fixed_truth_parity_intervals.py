"""Check twelve-edge path tables and full physical completions at a fixed truth word."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_weight, scattered
from check_physical_gate_graph import body_fixture
from disjoint_xor_parity_blocks import DisjointParityStage, from_block_clauses, interval_host_bound
from physical_xor_parent_law import ParentStage
from three_binary_matchings_on_the_path import accepts, encode, fixed_truth_blocks, matchings
from xor_output_parity_path import ParityPath, ParityStage


def fiber_controls():
    checked = 0
    for clauses in ([(1, 1, 1)], [(-2, 1, -2)], [(2, -1, 3), (-3, 1, -2)]):
        n = 36*len(clauses)
        path = [(j, j+1) for j in range(n)]
        index = dict(zip(path, range(n)))
        layers = matchings(clauses)
        for assignment in range(1 << max(abs(v) for row in clauses for v in row)):
            tables = fixed_truth_blocks(path, clauses, assignment)
            actual = {sum(b << index[e] for (edges, _), pattern in zip(tables, patterns)
                          for e, b in zip(edges, pattern))
                      for patterns in product(*(patterns for _, patterns in tables))}
            expected = set()
            for labels in product((None, 0, 1, 2), repeat=len(clauses)):
                try:
                    word = encode(clauses, assignment, labels)
                except ValueError:
                    continue
                assert all(accepts(layer, word) for layer in layers)
                expected.add(word)
            assert actual == expected
            checked += len(actual)
    return checked


def printed_control():
    clauses = [(1, -2, 1)]
    k = 36
    scopes = [(e, e+1) for e in range(k) for _ in range(24)]
    rows, _, labels = body_fixture(k+1, scopes, None, 1, 2, 7239)
    path = list(zip(labels, labels[1:]))
    stage = from_block_clauses(rows, 2, 19, fixed_truth_blocks(path, clauses, 1)).stage
    assert sorted(map(len, stage.blocks)) == [1]*24+[12]
    assert all(len(copies) == 24 for block in stage.blocks for copies in block)
    # The arbitrary chart order can bring any two work blocks to one spacer.
    assert max(map(len, stage.by_vertex)) <= 26
    for v in Random(399).sample(range(len(stage.base.ports)), 128):
        neighbors = stage.port(v) | {v}
        selectors = sum(u < stage.base.n for u in neighbors)
        assert selectors <= 11546 and len(neighbors)-selectors <= 96820
    assert interval_host_bound(12, 2) < F(68, 1000) < F(1, 8)
    return len(rows), sum(map(len, stage.by_vertex)), len(stage.base.ports)


def validation_controls():
    body, _, _ = scattered(edge_count=14)
    path = tuple((i, i+1) for i in range(14))
    def table(edges):
        return edges, [(0,)*len(edges)]

    # Reversing the listed columns changes their meaning, not interval membership.
    DisjointParityStage(body.stage, [table(path[1:13][::-1])], 2)
    DisjointParityStage(body.stage, [table(path[::4])], 2)
    for tables in ([table(path[:13])], [table(path[::2])],
                   [table(path[1:13]), table((path[0], path[-1]))]):
        try:
            DisjointParityStage(body.stage, tables, 2)
        except ValueError:
            continue
        raise AssertionError("accepted an uncertified path partition")


def physical_control():
    clauses, assignment = [(-1, 2, 1)], 1
    body, rows, _ = scattered(edge_count=36, signed_edge=None)
    # The finite control has two copies per edge, one selector and all parents free.
    source = ParentStage(body.stage.base, body.stage.reads, body.stage.count)
    body = replace(body, stage=source)
    path = [(i, i+1) for i in range(36)]
    stage = DisjointParityStage(source, fixed_truth_blocks(path, clauses, assignment), 2)
    words = [encode(clauses, assignment, [label]) for label in (None, 2)]
    # Sum each pair of output copies explicitly, with a marked endpoint in the
    # twelve-edge table. Work tables retain the actual literal signs and trits.
    block = next(i for i, edges in enumerate(stage.blocks) if len(edges) == 12)
    mark = next(j for j, (g, _) in enumerate(stage.base.letters) if g in stage.members[block])
    h = {p: p % 2 for p in range(source.count)}
    for phase, color in product(range(2), range(3)):
        colors = {mark: color, (mark+1) % len(stage.base.letters): (color+1) % 3}
        marked = stage.tables(block, (phase,), h, colors, {mark})
        edge_weights = []
        for e, copies in enumerate(stage.blocks[block]):
            output = [[sum(w for w, word in zip(table, stage.base.groups[g].words) if word[0] == bit)
                       for bit in (0, 1)] for g, table in zip(copies, marked[2*e:2*e+2])]
            a, b = output
            edge_weights.append((a[0]*b[0]+a[1]*b[1], a[0]*b[1]+a[1]*b[0]))
        direct = sum(prod(pair[(word >> (12+i)) & 1] for i, pair in enumerate(edge_weights))
                     for word in words)
        assert stage.block_mass(block, marked) == direct
    lo, hi = local_interval(stage, F(1, 8))
    summed_lo = summed_hi = 0
    for word in words:
        pins = {e: (word >> j) & 1 for j, e in enumerate(path)}
        left, right = local_interval(ParityStage(source, pins, 2), F(1, 8))
        summed_lo += left
        summed_hi += right
    assert 0 < lo <= summed_hi and summed_lo <= hi <= F(9, 8)*lo
    rng = Random(21338)
    draw = ParityPath(body, stage).prepare_sampler()
    for _ in range(2):
        bits, colors = draw(rng)
        work = tuple(tuple(bits[x] for x in ids) for ids in body.work_ids)
        parents = tuple(bits[x] for x in body.parent_ids)
        selectors = tuple(bits[x] for x in body.selector_ids)
        assert stage.allowed(work)
        actual = literal_weight(rows, stage.base, bits, colors)
        assert stage.atom_weight(parents, (selectors, work, colors)) == actual > 0
        assert F(actual, hi) <= F(actual, lo) <= F(9, 8)*F(actual, hi)
    return len(rows), len(words), 2


if __name__ == "__main__":
    print("Fixed-truth syndromes checked against all three matchings:", fiber_controls(), flush=True)
    validation_controls()
    print("Printed rows, parent incidences and host sites:", printed_control(), flush=True)
    print("Finite physical rows, separate pinned counts and scored full draws:", physical_control())
