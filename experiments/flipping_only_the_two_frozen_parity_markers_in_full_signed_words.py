"""Full signed tests for two opposite forced parity bits on the same ordered checks."""
from collections import Counter
import numpy as np
from check_both_alignments_on_dense_signed_placements import extend
from check_common_zeros_against_four_numbered_demand_rows import paper
from challenging_adaptive_affine_markers_on_a_fixed_numbered_carrier import F, trial, join, AffinePrint, outer


def forced(s, prefix):
    i = len(prefix)
    p = AffinePrint(s, i, fixed=prefix)
    # Materialize the unique legal pair directly from the unrestricted
    # cosets of the numbered chain sums.
    options = [join(trial(p, b)) for b in (0, 1)]
    (b, word), = [(b, w) for b, words in enumerate(options) for w in words]
    assert word == prefix+(b, 1)
    W = options[b][word]
    # Random names are assigned in the original input order. Change the
    # within-bank placement to a reverse suffix of the indexed positions.
    selected = set()
    for g, d in zip(p.pools, W, strict=True):
        selected.update(sorted(g)[-(59+d):])
    bits = {j: int(t in selected) ^ int(p.mask[t] < 0) for t, j in enumerate(p.ids)}
    full, total = extend(p, b, bits)
    assert len(full)-1 > 0
    changed = full.copy()
    changed[1:3] ^= 1
    assert changed[1] == changed[2] == 1-b
    header = np.array(p.header)
    assert (changed[abs(header)] == (header > 0)).any(axis=1).all()
    bad = []
    start = p.start
    row = len(header)
    # Every bank depends only on sites, its private names and constant 3.
    assert min(map(abs, p.mask)) >= 6
    touched = Counter()
    for q, signal, _ in p.packets:
        _, template, private, names = paper(q, len(signal))
        if 1 in signal or -1 in signal:
            m = np.zeros(max(max(private), max(names))+1, dtype=np.int32)
            m[3] = 3
            m[names] = signal
            m[private] = np.arange(start, start+len(private))
            clause = m[abs(template)]*np.sign(template)
            touched[q] += int((abs(clause) == 1).sum())
            for j in np.flatnonzero(~(changed[abs(clause)] == (clause > 0)).any(axis=1)):
                bad.append((q, int(row+1+j), tuple(map(int, clause[j]))))
        start += len(private)
        row += len(template)
    assert touched == {3: 6, 5: 10}
    assert (len(full)-1, total) == (3572882, 48094950)
    assert [z[:2] for z in bad] == [(3, 77557-b), (5, 2651991+b)]
    print("forced", prefix, b, len(full)-1, total, bad, flush=True)


if __name__ == "__main__":
    s = outer(4, F)
    for prefix in ((0, 0), (0, 1)):
        forced(s, prefix)
