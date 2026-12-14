"""The two full arms and all mixed old positions on a shared SAT marker."""

from fractions import Fraction
from itertools import product

import numpy as np
from a_single_live_row_for_two_opposite_demand_bodies import Joined, exchange, miniature
from crossed_charge_graphs_with_separate_token_pools import bit, shift_name
from one_demand_block_per_numbered_clause import Expanded, Numbered
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support, alphabet
from shared_demand_sites_in_two_cubic_charge_graphs import FrozenForest, holds


def budget():
    assert Fraction(12, 960) + Fraction(8, 4096) + Fraction(1, 2000) < Fraction(15, 1000)
    assert Fraction(15, 8192) + Fraction(8, 32768) + Fraction(1, 2000) < Fraction(3, 1000)
    for a, b, c, p in (
        (101, 101, 98, Fraction(14, 15)),
        (101, 26, 9, Fraction(2, 3)),
        (26, 101, 19, Fraction(4, 5)),
    ):
        exp = 119 * 100 * c
        u = (3**a * 5**b * 2**14) ** 250 * p.numerator**exp
        v = p.denominator**exp
        assert u < v
        print("strict ratio", a, b, c, "bits of slack", v.bit_length() - u.bit_length())
    for n in (4, 5, 8, 11):
        d = 14 * n + len(alphabet(n))
        D = 256 * d
        m = 4000 * D.bit_length()
        N = m * D
        s = m * 99 // 100
        K, r = divmod(30 * N // 4000 - (n + 1), s)
        assert N // 100 == N // 500 + (m // 125) * (D // 16) + K * s + r + n + 1
        assert 3 * D <= 400 * K and 2500 * K < 19 * D
        assert K * 262144 >= 2 * D * 960
        J = K + 1 + d
        H = D - J - d - 1
        low = (119 * D + 249) // 250
        avail = min(H - 2 * K, 128 * d - 1 - K, 127 * d - J - K)
        assert low <= avail
        calls = (K - d + 1) * (N // 2048 + 1) - 1
        print("input", n, "K,r", K, r, "supply", avail, low, "excluded", calls, calls // 2)
        if n == 4:
            assert (K, r, avail, low, calls) == (170, 39595, 10747, 10724, 54780082)


def source():
    S = Support.small(3)
    inputs = []
    for h, mask in enumerate((251, 223)):
        F = S.input(mask)
        sol = [
            x
            for x in product(range(2), repeat=3)
            if all(
                not (mask >> i) & 1 or any(x[abs(c) - 1] == (c > 0) for c in row)
                for i, row in enumerate(S.clauses)
            )
        ]
        assert sol == [(h, 1 - h, h)]
        inputs.append(F)
        # The 15^3 old assignments parameterize the two complete
        # unamplified affine solutions together at each mark.
        for b in range(2):
            raw = np.array([S.unamplified(mask, x, 0, b) for x in product(range(15), repeat=3)])
            for q in (3, 5):
                check = np.array(F.left[q])
                assert np.all((raw @ check.T) % q == np.array(F.right(q, 0, b)))
            survive = np.all(raw != 0, axis=1)
            assert np.count_nonzero(survive) == int(h == b)
            if b == h:
                assert np.array_equal(raw[survive][0], S.unamplified(mask, sol[0], 0, b))
            planted = np.array(S.unamplified(mask, (b - 1,) * 3, 0, b))
            assert np.all((planted + 1) % 15)
            print("old", mask, b, int(survive.sum()), "source after shift", sum((planted + 1) % 15))
    combined = Joined(*inputs)
    host = combined.host().blank
    # Both ordinary together give no common mark.
    for q in (3, 5):
        for b in range(2):
            assert combined.separate(q, host.right(q, 0, b)) == tuple(
                s.right(q, 0, b) for s in inputs
            )


def choices(F, b):
    words = []
    for q in (3, 5):
        opts = [v for v in product(range(q), repeat=F.size) if F.valid(v, 0, b, q)]
        assert len(opts) == q ** (F.size - len(F.left[q]))
        words.append(opts)
    return sorted(
        tuple((10 * a + 6 * c) % 15 for a, c in zip(x, y, strict=True))
        for x, y in product(*words)
        if all(a or c for a, c in zip(x, y, strict=True))
    )


def marks():
    for h, t in product(range(2), repeat=2):
        P = miniature(h, t)
        assert [len(choices(P, b)) for b in (h, 1 - h)] == [14, 10 * t]
        honest = choices(miniature(h, 0), h)
        assert all(w in choices(P, h) for w in honest if w[-1] % 3 == 0)
    pairs = []
    for h in (0, 1):
        join = exchange(h)
        p = join.host()
        F = p.blank
        for b in (0, 1):
            for q in (3, 5):
                assert join.separate(q, F.right(q, 0, b)) == (
                    join.left.right(q, 0, b),
                    join.right.right(q, 0, b),
                )
            listed = choices(F, b)
            expected = sorted(
                x + y for x, y in product(choices(join.left, b), choices(join.right, b))
            )
            assert listed == expected and len(listed) == 140 * (b == h)
        w = choices(F, h)[0]
        print("shared mark", h, "first", w, flush=True)
        pairs.append((Expanded(p, 0, 0), Numbered(6, 1, 0, F.neutral, 0, 0), w, join))
    return pairs


def verify(h, pairs):
    p, idx, w, join = pairs[h]
    other, alt, _, rival = pairs[1 - h]
    assert idx.count == alt.count == 13636322 and idx.names == alt.names == 1279905
    assert p.header == other.header and p.pools == other.pools and p.mask == other.mask
    assert p.swaps == other.swaps and p.start == other.start
    assert len(p.header) == 2122 and len(p.packets) == 492
    ctrl = p.controls(h, p.word([v - 1 for v in w]))
    assert all(holds(row, ctrl) for row in p.header)
    k = len(p.header)
    failures = []
    edits = 0
    for one, two in zip(p.modules(), other.modules(), strict=True):
        q, g, raw, names, priv, start = one
        assert two[0] == q and two[2] == raw and one[4:] == two[4:]
        d = two[3]
        assert set(d) == set(names) and all(abs(d[x]) == abs(y) for x, y in names.items())
        local = {i: bit(ctrl, names[i]) for i in g.source}
        flow, error = FrozenForest(g).complete(g, q, local)
        assert error == 0
        word = dict(local)
        for v, edges in g.inc.items():
            view = g.view(q, v, local.get(g.pin.get(v), 0), (flow[e] for e in edges))
            for j, b in view.items():
                assert word.setdefault(j, b) == b
        for j in priv:
            ctrl[names[j]] = word[j]
        changed = names != d
        for row in raw:
            r = tuple(shift_name(names, v) for v in row)
            assert holds(r, ctrl)
            if changed:
                u = tuple(shift_name(d, v) for v in row)
                if u != r:
                    assert idx.clause(k, join.entry) == r and alt.clause(k, rival.entry) == u
                    assert sum(a != b for a, b in zip(r, u)) == 1
                    edits += 1
                    if not holds(u, ctrl):
                        failures.append(k)
            k += 1
    assert k == idx.banks
    for pool, side in zip(p.pools, p.swaps, strict=True):
        for row in p.banks(pool, side, start, ctrl):
            assert holds(row, ctrl)
            k += 1
        start += 120 * 264
    assert k == idx.count and len(ctrl) == idx.names == start - 1
    assert set(ctrl) == set(range(1, start))
    assert edits == 1620 and len(failures) == 270
    print(
        "verified",
        h,
        "bits",
        len(ctrl),
        "clauses",
        k,
        "edited",
        edits,
        "stale losses",
        len(failures),
        failures[0],
        failures[-1],
        flush=True,
    )


if __name__ == "__main__":
    budget()
    source()
    pair = marks()
    for h in (0, 1):
        verify(h, pair)
