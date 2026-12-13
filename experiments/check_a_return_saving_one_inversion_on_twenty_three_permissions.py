"""Emit both optimal selectors on the same 23 independent positive wires."""

from itertools import combinations

import numpy as np

from check_eleven_hall_runs_on_two_free_three_by_three_blocks import F, PAIR, verified_pair
from check_hall_runs_on_ordered_triangular_blocks import canonical, worst_chain
from check_the_seventeenth_hall_run_on_eleven_per_shore import decode_panels, native
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_runs_on_ordered_triangular_blocks import local_starts, set_bits


def assemble(names, ranks, t, returning):
    circuit = GateList(18+t)
    panels, counts = [], []

    def panel(size, wires, local, levels):
        thresholds, starts = local_starts(circuit, list(wires), (1 << len(wires))-1,
                                          local, levels)
        counts.extend(thresholds)
        panels.append((size, starts))

    one = [((w & 7) | ((w >> 6) & 7) << 3) if w else 0 for w in names[:512]]
    if returning:
        panel(6, range(18), names, ranks)
    else:
        for base in (0, 9):
            panel(3, range(base, base+9), one, ranks[:512])
    for i in range(18, 18+t):
        counts.append(i)
        panels.append((1, [{3: i}]))
    assert len(counts) == 12+t-int(returning)
    return decode_panels(circuit, panels, counts), one


def position(i):
    return divmod(i, 3) if i < 6 else (i-4, 0)


def permits(gs, i, j):
    n = 4+len(gs)
    if j >= 2*n:
        return False
    if j < n or i >= n:
        return True
    a, p = position(i)
    b, q = position(j-n)
    return a > b or (a == b and ((gs[a] >> (3*p+q)) & 1))


def bits(values):
    return int.from_bytes(np.packbits(values, bitorder="little").tobytes(), "little")


def reference(names, one, t, returning):
    n = 6+t
    if returning:
        base = np.asarray(names, dtype=np.uint32)
    else:
        a = np.array([canonical(3, 2, 0, w) if w else 0 for w in one], dtype=np.uint32)
        b = np.array([canonical(3, 2, 1, w) if w else 0 for w in one], dtype=np.uint32)
        base = np.where(a[None, :] != 0, a[None, :], b[:, None]).ravel()
    later_rows = (1 << n) - 64
    extended = (base & 63) | ((base >> 6) << n) | later_rows
    for z in range(1 << t):
        first = (z & -z).bit_length()-1
        start = first + 6
        alternate = ((1 << n)-(1 << start)) | (((1 << (start+1))-1) << n) if z else 0
        yield np.where(base != 0, extended, np.uint32(alternate))


def full(program, positive, opposite, expected):
    width = 1 << 14
    universe = (1 << width)-1
    low = np.arange(width, dtype=np.uint32)
    lower = [bits((low >> i) & 1) for i in range(14)]
    checked = 0
    for words in expected:
        for at in range(0, len(words), width):
            batch = words[at:at+width]
            inputs = lower + [universe if (checked >> i) & 1 else 0
                              for i in range(14, program.inputs)]
            trace = program.evaluate(inputs, universe)
            live = bits(batch != 0)
            for i, (a, b) in enumerate(zip(positive, opposite, strict=True)):
                wanted = bits((batch >> i) & 1)
                assert trace[a] == wanted and trace[b] == (live ^ wanted)
            checked += width
            del trace
    assert checked == 1 << program.inputs
    return checked


def attaining(program, positive, names, ranks, one, t, returning):
    if returning:
        path = list(worst_chain(PAIR, names, ranks))
    else:
        p = list(worst_chain(F, one, ranks))
        path = [a | F << 9 for a in p] + [b << 9 for b in p[1:]]
    high = ((1 << t)-1) << 18
    samples = [m | high for m in path]
    for i in range(t):
        high ^= 1 << (18+i)
        samples.append(high)
    assert samples[-1] == 0 and len(samples) == program.inputs+1
    assert all(a > b and (a ^ b).bit_count() == 1 for a, b in zip(samples, samples[1:]))
    raw = [sum(((m >> i) & 1) << j for j, m in enumerate(samples))
           for i in range(program.inputs)]
    trace = program.evaluate(raw, (1 << len(samples))-1)

    def read(wires, j):
        return sum(((trace[v] >> j) & 1) << i for i, v in enumerate(wires))

    gs = [(m & F, (m >> 9) & F, *(m >> (18+j) & 1 for j in range(t))) for m in samples]
    words = [read(positive, j) for j in range(len(samples))]
    for g, w in zip(gs, words, strict=True):
        if w:
            assert w.bit_count() == 7+t
            assert all(permits(g, a, b) for a, b in combinations(set_bits(w), 2))
    starts = [i for i, w in enumerate(words) if w and (not i or w != words[i-1])]
    assert len(starts) == 12+t-int(returning)
    assert len(set(read(program.inversions, i) for i in starts)) == len(starts)
    assert len(program.inversions) == program.ops.count(2) == (len(starts)-1).bit_length()
    print('Runs and returning flag', len(starts), returning, flush=True)
    if returning:
        a_mask = 7 | (7 << (6+t))
        assert [(words[j] & a_mask).bit_count() for j in starts[:3]] == [4, 3, 4]
        k = starts[2]
        print('On the return', [(hex(samples[j]), hex(words[j])) for j in (k-1, k)])
        return [(gs[j], words[j]) for j in (k-1, k)]


def check():
    t = 5
    names, ranks = verified_pair()
    for returning in (False, True):
        (program, positive, opposite, size), one = assemble(names, ranks, t, returning)
        checked = full(program, positive, opposite, reference(names, one, t, returning))
        print('Returns, inputs, ordinary and signed entries, NOTs, masks checked',
              returning, program.inputs, size, len(program.ops), len(program.inversions),
              checked, flush=True)
        records = attaining(program, positive, names, ranks, one, t, returning)
        if returning:
            native(records, side=6+t, permission=permits)


if __name__ == '__main__':
    check()
