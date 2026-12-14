"""Optimal common SAT words on the small print and all-template error budgets."""

from itertools import combinations, product

import numpy as np
from check_distinct_full_words_under_hidden_demand_masks import host
from check_sparse_sign_reads_on_masked_demand_rows import dim, micro
from crossed_charge_graphs_with_separate_token_pools import bit, shift_name
from disjoint_ternary_tests_for_imperfect_demand_words import lower_costs
from one_demand_block_per_numbered_clause import Expanded, Numbered
from shared_demand_sites_in_two_cubic_charge_graphs import FrozenForest, holds
from spurious_covers_from_certified_upper_multipliers import growth


def midpoint(p, rival):
    ctrl = p.controls(1, p.word([0, 5, 5]))
    remaining = [35, 32]
    delta = 0
    for (q, s, a), (q2, t, b) in zip(p.packets, rival.packets, strict=True):
        assert (q, a) == (q2, b)
        for i, (x, y) in enumerate(zip(s, t, strict=True)):
            if x != y:
                assert x == -y and q == 3
                u = bit(ctrl, x)
                if remaining[u]:
                    remaining[u] -= 1
                    s[i] = y
                    delta += 1 - 2 * u
    assert remaining == [0, 0] and delta == 3
    return p


def replay(mode):
    targets = [Expanded(host(z), 0, 0) for z in range(3)]
    p = Expanded(host(0), 0, 0)
    if mode:
        midpoint(p, targets[mode])
    idx = Numbered(3, 1, 0, host(0).blank.neutral, 0, 0)
    ctrl = p.controls(1, p.word([0, 5, 5]))
    assert all(holds(row, ctrl) for row in p.header)
    assert all(
        old.header == p.header and old.pools == p.pools and old.swaps == p.swaps for old in targets
    )
    losses = [0] * 3
    changes = [0] * 3
    k = len(p.header)
    for one, *rest in zip(p.modules(), *(t.modules() for t in targets), strict=True):
        q, g, raw, names, priv, start = one
        local = {i: bit(ctrl, names[i]) for i in g.source}
        flow, err = FrozenForest(g).complete(g, q, local)
        assert err == 0
        word = dict(local)
        for v, edges in g.inc.items():
            view = g.view(q, v, local.get(g.pin.get(v), 0), (flow[e] for e in edges))
            for name, b in view.items():
                assert word.setdefault(name, b) == b
        for j in priv:
            ctrl[names[j]] = word[j]
        edits = []
        for z, other in enumerate(rest):
            assert other[:3] == one[:3] and other[4:] == one[4:]
            if other[3] != names:
                edits.append((z, other[3]))
        for row in raw:
            r = tuple(shift_name(names, v) for v in row)
            assert holds(r, ctrl)
            for z, d in edits:
                u = tuple(shift_name(d, v) for v in row)
                if u != r:
                    assert sum(a != b for a, b in zip(r, u)) == 1
                    changes[z] += 1
                    losses[z] += int(not holds(u, ctrl))
            k += 1
    assert k == idx.banks
    for pool, side in zip(p.pools, p.swaps, strict=True):
        for row in p.banks(pool, side, start, ctrl):
            assert holds(row, ctrl)
            k += 1
        start += 120 * 264
    assert k == idx.count == 5533042 and len(ctrl) == idx.names == start - 1 == 505127
    estimates = lower_costs(idx, 2, 1, ctrl)
    assert losses == [estimates[i] for i in (1, 0, 2)]
    assert losses == [[0, 135, 135], [67, 68, 202], [67, 202, 68]][mode]
    assert changes == [6 * x for x in losses] and max(losses) * 32 < 3 * k
    print("word", mode, len(ctrl), k, losses, changes, flush=True)
    # Both common names and logical bits can be damaged without changing the guarantee.
    ctrl[3] = 1
    ctrl[4] = 1
    ctrl[idx.last] = 1
    for j in idx.public.pools[1][::2]:
        ctrl[j + 6] ^= 1
    est = lower_costs(idx, 2, 1, ctrl)
    assert est[0] + est[2] == 270
    for j, old in enumerate(targets):
        loss = 0
        for q, g, raw, names, priv, start in old.modules():
            if q == 5:
                break
            if start <= idx.start[3] + 2 * idx.shape[3].private:
                continue
            loss += sum(not holds(tuple(shift_name(names, v) for v in row), ctrl) for row in raw)
        assert loss >= est[(1, 0, 2)[j]]
        print("header and site damage", mode, j, est[(1, 0, 2)[j]], loss)


def rates():
    assert (129**80) < 2 * 128**80
    for a, b in product(range(136), repeat=2):
        costs = (a + b, 135 - a + b, 270 - a - b)
        assert min(costs) >= 0 and costs[0] + costs[2] == 270
        # Integer upper bound using the two successive chords at weight 1/4.
        a0, a1 = 540 - 3 * a, 135 + 3 * a
        b0, b1 = 540 - 3 * b, 135 + 3 * b
        assert 2 * (a0 * b0 + a1 * b0 + a1 * b1) <= 3 * 540**2
    for n in (4, 5, 11, 32):
        X = growth(n)
        s = 99 * X.m // 100
        K, r = divmod(31 * X.N // 4000 - (n + 1), s)
        J = K + 1 + X.d
        H = X.D - X.d - J - 1
        L = s * (X.d + 1) - r
        k = H * s * L
        P = H * s * J * X.m
        assert J // 4 * 2 * s >= L and (J + 3) // 4 <= X.d
        assert P <= 4 * k and k * 300 >= X.N**2 and 45 * H * s * J * s >= 90 * k
        print("parameters", n, "k", k, "tested", H * s * J * s)
    U, _ = micro()
    passed = 0
    for chosen in combinations(range(5), 3):
        cols = tuple(i for j in chosen for i in (2 * j, 2 * j + 1))
        A = U.masks[:, cols]
        assert dim(A) == 6
        table = np.array(list(product(range(3), repeat=7))) @ A % 3
        values, counts = np.unique(table, axis=0, return_counts=True)
        assert len(values) == 729 and set(counts) == {3}
        passed += 1
    print("joint projections", passed)


if __name__ == "__main__":
    for i in range(3):
        replay(i)
    rates()
