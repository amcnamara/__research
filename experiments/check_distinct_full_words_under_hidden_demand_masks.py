"""Physical mask interrogation, oracle discrimination, and scaled-anchor checks."""

from collections import Counter
from itertools import product

import numpy as np
from check_joint_queries_on_actual_normalized_demand_rows import (
    D,
    K,
    d,
    draw,
    m,
    outer,
    pack,
    pads,
    partial,
)
from crossed_charge_graphs_with_separate_token_pools import bit, module, shift_name
from masking_private_demand_rows_with_public_anchor_checks import AnchorChecks, emit
from one_common_pair_of_checks_for_all_affine_marker_queries import Queries
from one_demand_block_per_numbered_clause import Expanded, Numbered
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support
from reading_the_mask_from_a_complete_demand_word import from_word, recover
from shared_demand_sites_in_two_cubic_charge_graphs import FrozenForest, holds


def host(z):
    M = ((1, 0, 0), (0, 1, 0), (0, z, 1))
    return Support(Queries({3: M, 5: M[:2] + ((0, 0, 1),)}, {3: (1, 0, 0), 5: (0, 1, 1)}, 1, 3), ())


def local(q):
    p, raw, _ = module(q, 40 + q)
    j, e = next(iter(p.source.items()))
    X = p.real[q, e]
    Y = p.shift[q, e]
    names = (
        [j] + list(X) + list(Y) + [p.prefix[g, i] for g in (X, Y) for i in range(1, 4) if q == 5]
    )
    rows = [r for r in raw if set(map(abs, r)) <= set(names) | {3}]
    count = Counter()
    for bits in product(range(2), repeat=len(names)):
        word = dict(zip(names, bits))
        word[3] = 0
        if all(holds(r, word) for r in rows):
            x, y = ([word[i] for i in g] for g in (X, Y))
            assert x.count(1) == y.count(1) == 1
            a = x.index(1)
            b = y.index(1)
            assert (a - b) % q == bits[0]
            count[(a, b, bits[0])] += 1
    assert len(rows) == {3: 14, 5: 58}[q]
    assert count == Counter((a, (a - b) % q, b) for a, b in product(range(q), range(2)))
    print("port", q, len(rows), len(names), count)


def physical(z, short=True):
    h = host(z)
    p = Expanded(h, 0, 0, short=short)
    index = Numbered(3, 1, 0, h.blank.neutral, 0, 0, short=short)
    ctrl = p.controls(1, p.word([0, 5, 5]))
    assert all(holds(row, ctrl) for row in p.header) and ctrl[index.last] == 0
    k = len(p.header)
    hits = 0
    for q, g, rows, names, private, start in p.modules():
        local_bits = {i: bit(ctrl, names[i]) for i in g.source}
        tree = FrozenForest(g)
        flow, err = tree.complete(g, q, local_bits)
        assert err == 0
        word = dict(local_bits)
        for v, edges in g.inc.items():
            view = g.view(q, v, local_bits.get(g.pin.get(v), 0), (flow[e] for e in edges))
            for j, b in view.items():
                assert word.setdefault(j, b) == b
        for j in private:
            ctrl[names[j]] = word[j]
        for row in rows:
            r = tuple(shift_name(names, v) for v in row)
            assert holds(r, ctrl)
            k += 1
        assert len(g.source) == len(local_bits)
        hits += 1
    assert k == index.banks
    for pool, side in zip(p.pools, p.swaps, strict=True):
        for row in p.banks(pool, side, start, ctrl):
            assert holds(row, ctrl)
            k += 1
        start += 120 * 264
    assert len(ctrl) == index.names == start - 1 and k == index.count
    assert set(ctrl) == set(range(1, start))
    # Input to this step is the public layout and full output only.
    got = {
        (q, i, j): from_word(index, q, i, j, ctrl)
        for q, i, j in product((3, 5), range(3), range(3))
    }
    assert all(h.blank.left[q][i][j] == c for (q, i, j), c in got.items())
    mask = recover(host(0).blank.left[3], [2], [1], [[1]], lambda q, i, j: got[q, i, j])
    assert mask.tolist() == [[z]]
    print("complete", z, len(ctrl), k, hits, len(got), "read", int(mask[0, 0]), flush=True)
    return index


def one_query(index):
    addresses = [index.probe(3, 2, 1, r) for r in (0, 1)]
    signs = np.ones((3, 3), dtype=np.int64)
    for z in range(3):
        for t, (k, u, v) in enumerate(addresses):
            value = index.clause(k, lambda q, i, j, z=z: host(z).blank.left[q][i][j])[u]
            assert abs(value) == index.last
            signs[1 + t, z] = v * value // index.last * (-1) ** t
    # Relabel and rephase the two known response branches, then
    # remove an irrelevant global phase from query state zero.
    signs[[1, 2]] = -signs[[2, 1]]
    signs[:, 0] *= -1
    I = np.eye(3, dtype=np.int64)
    J = np.ones((3, 3), dtype=np.int64)
    U = 2 * J - 3 * I
    assert np.array_equal(signs, J - 2 * I) and np.array_equal(U @ U, 9 * I)
    assert np.array_equal(U @ signs, 6 * I - J)
    assert np.array_equal((U @ signs) ** 2, 24 * I + J)
    for s in signs.T:
        B = 5 * (6 * I - J) - 9 * np.outer(s, s)
        # Exact PSD by all principal minors.
        assert all(
            B[i, i] >= 0 and B[i, i] * B[j, j] >= B[i, j] ** 2
            for i, j in product(range(3), repeat=2)
        )
        assert (
            sum(B[0, i] * (B[1, i - 2] * B[2, i - 1] - B[1, i - 1] * B[2, i - 2]) for i in range(3))
            == 0
        )
    print("one query", addresses, "probabilities /27", ((U @ signs) ** 2).tolist())


def scaled():
    X = draw()
    mult = X[3][0]
    rows = pack(3, mult)
    old = rows.assemble(mult)
    P = pads(3)
    primary = {i: mult[i] for i in P[: K + 1]}
    extra = {i: mult[i] for i in P[K + 1 :]}
    V = rows.residuals[P[0], :, P[0] * m : (P[0] + 1) * m]
    U = AnchorChecks.build(rows.upper, V, primary, extra, partial)
    coins = np.random.default_rng(1447).integers(0, 3, size=(260, 9))
    new, changed, _ = emit(rows, U, mult, coins, first_top=d - 3)
    rhs = {q: outer.blank.neutral[q] + (0,) * (1280 - 47) for q in (3, 5)}
    F = Numbered(D * m, 3, 8, rhs, 255, 0)
    accesses = set()

    def oracle(k):
        assert k not in accesses
        accesses.add(k)
        return F.clause(k, lambda q, i, j: new[i, j] if q == 3 else None)

    back = recover(
        old, changed, U.coordinates, U.masks, lambda q, i, j: F.coefficient(q, i, j, oracle)
    )
    assert np.array_equal(back, coins) and len(accesses) == 4680
    print("scaled", back.shape, "recovered from", len(accesses), "numbered reads")


if __name__ == "__main__":
    for q in (3, 5):
        local(q)
    for z in range(3):
        idx = physical(z)
    one_query(idx)
    physical(1, False)
    scaled()
