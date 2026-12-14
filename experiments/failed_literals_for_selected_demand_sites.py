"""Unit and failed-literal derivations for the numbered one-completion print.

No residue solver. The only polarity choices tested inside a packet are the
two extreme completions of the remaining interval of link weights.
"""

from itertools import islice

import numpy as np
from inverse_rank_on_balanced_demand_words import numbered
from one_physical_word_per_marked_demand_cover import additions
from physical_fibers_above_a_signed_demand_cover import paper


def pins(p, mark, digits):
    """External assumptions are just the marker and the signed ordered sites."""
    assert mark in (0, 1) and len(digits) == len(p.pools) and all(1 <= w <= 14 for w in digits)
    return [1 if mark else -1] + [
        p.mask[j] if i < 59 + w else -p.mask[j]
        for g, w in zip(p.pools, digits, strict=True)
        for i, j in enumerate(g)
    ]


def extra(p):
    return (-3, 4, -p.mask[p.pools[0][0]])


def assign(z, units):
    ids = abs(units)
    bits = np.sign(units)
    if np.any(z[ids] * bits == -1):
        return False
    z[ids] = bits
    return bool(np.all(z[ids] == bits))


def unit(z, data):
    """Ordinary unit propagation. No access to field operations or the chart."""
    a = abs(data)
    signs = np.sign(data).astype(np.int8)
    while True:
        state = z[a] * signs
        keep = ~np.any(state == 1, axis=1)
        unknown = (state == 0).sum(axis=1)
        if np.any(keep & (unknown == 0)):
            return False
        live = keep & (unknown == 1)
        if not live.any():
            return True
        if not assign(z, data[live[:, None] & (state == 0)]):
            return False
        keep &= unknown > 1
        a, signs, data = a[keep], signs[keep], data[keep]


def fails(z, block, x):
    assert z[abs(x)] == 0
    # A trial touches only this block. Restore even conflicting writes.
    ids = np.unique(abs(block))
    assert abs(x) in ids
    old = z[ids]
    z[abs(x)] = np.sign(x)
    try:
        return not unit(z, block)
    finally:
        z[ids] = old


def header(p, table, z, shortcut):
    # The first seven clauses alone prove the pads, without a fixed pad axiom.
    if shortcut:
        table = np.vstack([table, extra(p)])
        assert fails(z, table, 3)
    else:
        trial = z.copy()
        trial[3] = 1
        for y in (4, -4):
            assert fails(trial, table, y)
    z[3] = -1
    assert fails(z, table, 4)
    z[4] = -1
    assert unit(z, table)
    assert z[5] == -1


def peel(z, block, links, report):
    """Unit propagation on this packet only; try a failed literal at an end."""
    if not unit(z, block):
        return False
    high = False
    while True:
        remaining = [j for j in links if z[j] == 0]
        if not remaining:
            return True
        x = remaining[-1] if high else -remaining[0]
        if not fails(z, block, x):
            # A nonconflict yields no inference whatsoever.
            report["no inference"] += 1
            assert not high
            high = True
            continue
        report["failed"] += 1
        z[abs(x)] = -np.sign(x)
        if not unit(z, block):
            return False


def blocks(p):
    # Skip the parent rank suffix; take only the old indexed stream.
    return islice(numbered(p), 1 + len(p.packets) + len(p.pools))


def derive(p, input_bits, report, *, shortcut=False):
    last, test = additions(p)
    z = np.zeros(last + 1, dtype=np.int8)
    assert assign(z, np.array(input_bits))
    stream = blocks(p)
    hdr = next(stream)
    header(p, hdr, z, shortcut)
    report["clauses"] += len(hdr) + int(shortcut)
    off = 0
    first = p.start
    for j, (q, seq, links) in enumerate(p.packets):
        assert not np.any(z[[abs(v) for v in seq[: len(seq) - len(links)]]] == 0)
        t = off + 101 + (q - 1 if links else 0)
        block = np.vstack((next(stream), test[off:t]))
        off = t
        report["clauses"] += len(block)
        if not peel(z, block, links, report):
            report["rejected"] = (q, j)
            assert not links
            return None
        end = first + len(paper(q, len(seq))[2])
        assert np.all(z[first:end] != 0)
        assert np.all((z[abs(block)] == np.sign(block)).any(axis=1))
        first = end
    for group in stream:
        block = np.vstack((group, test[off : off + 132]))
        off += 132
        report["clauses"] += len(block)
        assert unit(z, block)
        assert np.all((z[abs(block)] == np.sign(block)).any(axis=1))
    assert off == len(test)
    assert np.all(z[1:] != 0) and np.all((z[abs(hdr)] == np.sign(hdr)).any(axis=1))
    assert not shortcut or any(z[abs(i)] == np.sign(i) for i in extra(p))
    word = (z > 0).astype(np.uint8)
    word[0] = 2
    return word
