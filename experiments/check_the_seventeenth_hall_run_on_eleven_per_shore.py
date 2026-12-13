"""Emit and run the rooted Hall grid selector with zero to three one-bit blocks."""

from hashlib import sha256
from itertools import combinations
from random import Random

import numpy as np

from check_hall_runs_on_ordered_triangular_blocks import worst_chain
from check_nine_constant_runs_for_a_side_four_hall_witness import certified_selector
from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from check_the_thirty_third_hall_run_on_numbered_permissions import OriginalRows
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from hall_runs_on_ordered_triangular_blocks import local_starts, set_bits, submasks
from packed_words_on_fixed_half_clique_permissions import packed_native_word


ROOT = 0xff77


def turn(g):
    # Reflect just the column coordinate. This sends ff77 to ffee.
    return sum(1 << (e ^ 3) for e in set_bits(g))


def labels():
    old, levels = certified_selector()
    assert levels[ROOT] == 8 and levels[turn(ROOT)] == 7
    selected, rank = bytearray(65536), bytearray(65536)
    for g in submasks(ROOT):
        word = old[turn(g)]
        selected[g] = (word & 15) | sum(1 << (e ^ 3) for e in set_bits(word & 240))
        rank[g] = levels[turn(g)]
    return selected, rank


def compile_padded(selected, rank, padding, *, root=ROOT):
    c = GateList(2*root.bit_count()+padding)
    cursor, counts, panels = 0, [], []
    for _ in range(2):
        raw = [c.zero]*16
        for e in set_bits(root):
            raw[e] = cursor
            cursor += 1
        thresholds, starts = local_starts(c, raw, root, selected, rank)
        counts.extend(thresholds)
        panels.append((4, starts))
    for _ in range(padding):
        counts.append(cursor)
        panels.append((1, [{3: cursor}]))
        cursor += 1
    assert cursor == c.inputs
    return decode_panels(c, panels, counts)


def decode_panels(c, panels, counts):
    """Decode fixed-weight local names using their concatenated rank thresholds."""
    assert len(counts) == sum(len(levels) for _, levels in panels)
    total, tape = sorted_counts(c, counts)
    live = total[1]
    # On positives T1 is true. Merge zero with one in the rank decoder
    # and disable all reports at zero via the original positive live bit.
    flags = layer_flags(c, [c.one, *total[2:]], list(range(len(counts))))
    less = [c.zero]
    for f in flags[:-1]:
        less.append(c.either(less[-1], f))
    negated = invert_sort(c, tape, less)
    start = 0
    picks, words = [], []
    clear = live
    for size, levels in panels:
        picks.append(c.both(clear, counts[start]))
        clear = c.both(clear, negated[start])
        report = [c.zero]*(2*size)
        for j, labels_at_level in enumerate(levels):
            after = negated[start+j+1] if j+1 < len(levels) else c.one
            on = c.both(counts[start+j], after)
            for label, enabled in labels_at_level.items():
                chosen = c.both(on, enabled)
                for b in set_bits(label):
                    report[b] = c.either(report[b], chosen)
        words.append(report)
        start += len(levels)
    rows, columns = [], []
    for j, panel in enumerate(words):
        size = len(panel)//2
        first = c.fold(14, picks[:j], 0)
        last = c.fold(14, picks[j+1:], 0)
        rows.extend(c.either(first, c.both(picks[j], w)) for w in panel[:size])
        columns.extend(c.either(last, c.both(picks[j], w)) for w in panel[size:])
    result = rows + columns
    plain_size = len(c.ops)
    n = len(rows)
    _, tape = sorted_counts(c, result)
    opposite = invert_sort(c, tape, [c.zero]*(n+1) + [c.one]*(n-1))
    return c, result, [c.both(live, w) for w in opposite], plain_size


def local_position(i):
    return divmod(i, 4) if i < 8 else (i-6, 0)


def permits(masks, i, j):
    n = 6+len(masks)
    if j >= 2*n:
        return False
    if j < n or i >= n:
        return True
    r, u = local_position(i)
    s, v = local_position(j-n)
    return r > s or (r == s and (masks[r] >> (4*u+v)) & 1)


def reference(sample, selected):
    n = len(sample)+6
    for j, g in enumerate(sample):
        label = selected[g] if j < 2 else 3*g
        if label:
            start, size = (4*j, 4) if j < 2 else (6+j, 1)
            # All earlier columns and all later rows.
            base = (((1 << start)-1) << n) | ((1 << n) - (1 << (start+size)))
            rows = (label & ((1 << size)-1)) << start
            return base | rows | ((label >> size) << (n+start))
    return 0


def trace(selected, rank, padding, *, root=ROOT):
    circuit, wires, opposite, size = compile_padded(selected, rank, padding, root=root)
    allowed = (root, root) + (1,)*padding
    chain = [allowed]
    for i, g in enumerate(allowed):
        path = list(worst_chain(g, selected, rank)) if i < 2 else [1, 0]
        for h in path[1:]:
            chain.append((*chain[-1][:i], h, *chain[-1][i+1:]))
    rng = Random(130613)
    samples = [*chain]
    samples.extend(tuple(rng.getrandbits(16) & g for g in allowed) for _ in range(240))
    samples.extend((0, 0, *((x >> j) & 1 for j in range(padding))) for x in range(1 << padding))
    # Exhaust both diagonal tables separately with every other panel empty.
    for x in submasks(root):
        samples.extend(((x, 0, *(0,)*padding), (0, x, *(0,)*padding)))
    order = [(i, e) for i, g in enumerate(allowed) for e in set_bits(g)]
    reports = []
    for at in range(0, len(samples), 1024):
        batch = samples[at:at+1024]
        inputs = [sum(((gs[i] >> e) & 1) << j for j, gs in enumerate(batch)) for i, e in order]
        values = circuit.evaluate(inputs, (1 << len(batch))-1)
        def read(out, j):
            return sum(((values[p] >> j) & 1) << i for i, p in enumerate(out))
        for j, gs in enumerate(batch):
            actual = read(wires, j)
            assert actual == reference(gs, selected)
            assert read(opposite, j) == (((1 << len(wires))-1) ^ actual if actual else 0)
            if actual:
                assert actual.bit_count() == 9+padding
                assert all(permits(gs, i, k) for i, k in combinations(set_bits(actual), 2))
            reports.append(actual)
    starts = [j for j, w in enumerate(reports[:len(chain)]) if w and (not j or w != reports[j-1])]
    assert len(starts) == 2*rank[root]+padding and len(circuit.inversions) == (len(starts)-1).bit_length()
    assert circuit.ops.count(2) == len(circuit.inversions)
    print('Shore, inputs, gates before and after signed outputs, NOTs, cases, runs',
          8+padding, len(order), size, len(circuit.ops), len(circuit.inversions),
          len(samples), len(starts), flush=True)
    indices = starts[-1]-1, starts[-1]
    return [(chain[j], reports[j]) for j in indices]


def native(records, *, side=None, permission=permits):
    vertices = 2*(1 + (6+len(records[0][0]) if side is None else side))
    pairs = tuple(combinations(range(vertices), 2))
    layout = OriginalRows(vertices)
    before = None
    for gs, word in records:
        graph = np.array([permission(gs, *p) for p in pairs], dtype=np.uint8)
        missing = {p for p, b in zip(pairs, graph, strict=True) if not b}
        chosen, count, price = packed_native_word(vertices, set_bits(word), missing)
        bits = np.zeros(chosen.sites+1, dtype=np.uint8)
        data = chosen.first + chosen.reps
        bits[1:8*len(data)+1] = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder='little')
        assert layout.rows == count and sum(layout.costs(bits, graph)) == price == 0
        print('Last input masks, clique, named bits, rows, SHA-256 of uint8 including zero',
              gs, hex(word), chosen.sites, count, sha256(bits.tobytes()).hexdigest())
        if before is not None:
            old_bits, old_graph = before
            lost, = np.flatnonzero(old_graph != graph)
            assert layout.costs(old_bits, graph) == (0, 0, 0, 0, 1)
            print('Deleted cross-cell and sole lost one-based clause',
                  pairs[lost], count - 8*(len(pairs)-1-lost))
        before = bits, graph


if __name__ == '__main__':
    chosen, levels = labels()
    for t in range(4):
        last = trace(chosen, levels, t)
    native(last)
