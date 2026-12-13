"""Take only witnessed pair masks, losing all site and polarity information.

The supplied stream is a subset of mandatory K1 masks. The negative
examples and the all-mask guarantee rely on the separate mathematical proof.
"""
from itertools import product
from math import gcd

from crossed_charge_graphs_with_separate_token_pools import Cross, fast_spaces
from modular_transport_from_three_diagonal_bits import record
from shared_integer_from_numbered_cubic_tables import Space, totals
from signed_directions_in_several_numbered_field_rows import untyped, joint

VALUES = tuple(product((0, 1), repeat=3))


def actual_links(p, length):
    # Position each indicator at its actual numbered record, then permute
    # every label by the same bijection without allocating a tensor.
    assert gcd(19831, length) == 1
    def perm(i):
        assert 0 <= i < length
        return (19831*i+27723) % length

    t = {}
    for i in range(6, p.last):
        record(t, (perm(2*i-1), perm(2*i-2)), ((0, 1), (1, 0)))
    nrows = len(p.header)
    for _, _, raw, _, _, following in p.modules():
        nrows += len(raw)
    nvars = following-1+sum(120*(2*len(pool)-2) for pool in p.pools)
    truth = p.controls(p.sign, p.vector(p.sign*13))
    seen = 0
    for pool, side in zip(p.pools, p.swaps, strict=True):
        for a, b, c in p.banks(pool, side, following, truth):
            if 6 <= abs(b) < p.last:
                # Only link clauses have a site in the token print.
                assert a < 0 and c == 3
                scope = sorted((-a, abs(b), 3))
                key = (a, b, c)
                forbidden = tuple(int(-v in key) for v in scope)
                live = [z for z in VALUES if z != forbidden]
                alias = [r for r, z in enumerate(live) if z[0] == 0 and z[1] == int(b < 0)]
                r, = alias
                label = 2*nvars+7*nrows+r
                # With the padding and site fixed to falsify their literals,
                # the token must be absent. One compatible record remains.
                record(t, (perm(label), perm(2*abs(b)-2+int(b < 0))), ((0, 0), (1, 1)))
                seen += 1
            nrows += 1
        following += 120*(2*len(pool)-2)
    assert seen == p.n*120 and 2*nvars+7*nrows == length
    return t, perm, nvars


def exercise(p):
    nv, nc, length = p.score(p.sign, p.vector(p.sign*13))
    t, perm, original = actual_links(p, length)
    ids, = untyped(t)
    assert nv == original and len(ids) == p.n
    aliases = sum(i not in {perm(j) for d in p.ids for j in (d-1, d)} for i in ids)
    assert aliases >= 240
    for trial in (0, 1):
        fields = {}
        # Use the partition consequences verified separately by sparse
        # elimination on this very same file.
        for q, space in fast_spaces(p, trial, {}).items():
            g = fields[q] = Space(q, retain=ids)
            for row in space.rows.values():
                g.add({tuple(perm(j) for j in mon): a for mon, a in row.items()})
            for (i, j), pairs in t.items():
                flip = (1, 0) in pairs
                g.add({(i,): 1, (j,): 1 if flip else -1, (): -int(flip)})
        info = {}
        rows = joint(fields, ids, info)
        for q in fields:
            assert info[q] == (8, 8)
        allowed = [w for w in totals(len(ids), rows) if 120 <= w <= 133]
        assert bool(allowed) == (trial == p.sign)
        print('length, clauses, pair masks, selected, aliases, first, sign, trial, range',
              length, nc, len(t), len(ids), aliases, ids[:3], p.sign, trial, allowed)


if __name__ == '__main__':
    for sign in (0, 1):
        exercise(Cross(8, sign, 8317+sign))
