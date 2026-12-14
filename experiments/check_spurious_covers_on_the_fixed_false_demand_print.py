"""Replay the true identity-kernel subspace before expanding equal blocks."""

from itertools import product

import numpy as np
from check_both_alignments_on_dense_signed_placements import extend
from one_pair_of_signed_demand_matrices_for_every_formula_size import Printed
from spurious_covers_from_certified_upper_multipliers import compressed, growth, witness


def run():
    n = 4
    g = growth(n)
    h = compressed(n)
    s = h.input((1 << len(h.clauses)) - 1)
    assert len(h.clauses) == 32 and s.size == 90
    for bits in product(range(2), repeat=n):
        violations = [c for c in h.clauses if not any(bits[abs(a) - 1] == int(a > 0) for a in c)]
        assert len(violations) == 4
    p = Printed(h, (1 << len(h.clauses)) - 1, 0, mode="single")
    for b in (0, 1):
        w = witness(n, b)
        assert all(s.valid(w, 0, b, q) for q in (3, 5))
        assert all(sum(row) % q == 0 for q in (3, 5) for row in s.left[q])
        bits = p.word([a - 1 for a in w])
        raw = {p.ids[j]: a ^ int(p.mask[j] < 0) for j, a in enumerate(bits)}
        out, total = extend(p, b, raw)
        assert out[1] == b and (len(out) - 1, total) == (6379012, 81066590)
        assert len(p.packets) == 1808
        multiplicities = [g.m] * g.d + [127 * g.d * g.m, 128 * g.d * g.m]
        assert sum(multiplicities) == g.N
        ones = 0
        for pool, val, copies in zip(p.pools, w, multiplicities, strict=True):
            literals = np.asarray([p.mask[j] for j in pool])
            chosen = int(np.count_nonzero(out[abs(literals)] == (literals > 0)))
            assert chosen == 59 + val
            ones += chosen * copies
        print("Trial", b, "selected sites after repetition", ones, "out of", 133 * g.N, flush=True)


if __name__ == "__main__":
    run()
