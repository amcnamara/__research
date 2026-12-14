"""Physical replay of the two full-arm laws. Keep the other arm's ID gaps."""

from hashlib import sha256
from itertools import product

import numpy as np
from check_both_alignments_on_dense_signed_placements import fill_bank
from check_common_zeros_against_four_numbered_demand_rows import banks, complete, paper
from coupled_marginals_on_complete_ternary_and_quinary_checks import (
    WINDOW,
    fixture,
    words,
)
from dense_checks_on_numbered_demand_intervals import columns
from one_common_pair_of_checks_for_all_affine_marker_queries import AffinePrint


def place(p, s, mark, w, arm):
    """Keep the full shared assignment, and complete each selected prime exactly."""
    assert all(1 <= a <= 14 for a in w)
    assert tuple(q for q in (3, 5) if s.valid(w, 0, mark, q)) == arm
    x = p.word([int(a) - 1 for a in w])
    ctrl = p.controls(mark, x, field_only=None if len(arm) == 2 else arm[0])
    assert set(ctrl) == set(range(1, p.start))
    total = p.start + sum(len(paper(q, len(r))[2]) for q, r, _ in p.packets) + len(p.pools) * 31680
    assignment = np.full(total, 2, dtype=np.int8)
    for key, value in ctrl.items():
        assignment[key] = value

    def score(rows):
        assert (assignment[abs(rows)] == (rows > 0)).any(axis=1).all()
        return len(rows)

    count = score(np.array(p.header, dtype=np.int32))
    skipped = 0
    first = p.start
    for q, seq, _ in p.packets:
        _, raw, private, names = paper(q, len(seq))
        end = first + len(private)
        if q in arm:
            layout = np.zeros(max(max(private), max(names)) + 1, dtype=np.int32)
            layout[3] = 3
            layout[names] = seq
            layout[private] = np.arange(first, end)
            local = tuple(ctrl[abs(j)] ^ int(j < 0) for j in seq)
            assignment[first:end] = complete(q, local)
            count += score(layout[abs(raw)] * np.sign(raw))
        else:
            skipped += len(private)
        first = end
    cost = count
    for g, side in zip(p.pools, p.swaps, strict=True):
        t = [x[j] for j in g]
        rows, _ = banks(side, 0)
        out = fill_bank(t, side)
        assignment[first : first + len(out)] = out
        rename = np.zeros(137 + len(out), dtype=np.int32)
        rename[3] = 3
        rename[4:137] = [p.mask[j] for j in g]
        rename[137:] = np.arange(first, first + len(out))
        count += score(rename[abs(rows)] * np.sign(rows))
        first += len(out)
    assert first == len(assignment) and np.count_nonzero(assignment == 2) == 1 + skipped
    group = int(w[0])
    front = assignment[abs(np.array(p.mask)[list(p.pools[0])])]
    digest = sha256(
        front.tobytes() + assignment[total - 110 * 31680 : total - 109 * 31680].tobytes()
    ).hexdigest()[:20]
    print(
        "Passing",
        mark,
        arm,
        first - 1 - skipped,
        count,
        count - cost,
        "pin",
        group,
        digest,
        flush=True,
    )
    return digest


def bank_prefix():
    for side, w in product(range(2), range(1, 15)):
        t = np.arange(133) < 59 + w
        row = np.r_[np.zeros(4, dtype=int), t, fill_bank(t, side)]
        rules, _ = banks(side, 0)
        assert (row[np.abs(rules)] == (rules > 0)).any(axis=1).all()
        assert len(rules) == 549900
    print("All 28 literal token prefixes passed", flush=True)


def main():
    s = fixture()
    p = AffinePrint(s, 0)
    assert len(p.packets) == 4107
    for threshold in ((61, 69, 69), (69, 65, 65)):
        print(
            "Query signs",
            tuple(p.mask[p.pools[i][j - 1]] for i, j in zip(WINDOW, threshold, strict=True)),
        )
    bank_prefix()
    c = columns()
    # At the impossible trial, impose w_0=1. Choose each arm's first incident
    # field word separately. Other groups may have different common names.
    seen = set()
    for q in (3, 5):
        legal = words(c, q)
        m = legal[legal[:, 0] == 1][0]
        w = [1 if i == 0 else int(a) or q for i, a in enumerate(m)]
        seen.add(place(p, s, 0, w, (q,)))
    assert len(seen) == 1
    place(p, s, 1, [1] * 110, (3, 5))


if __name__ == "__main__":
    main()
