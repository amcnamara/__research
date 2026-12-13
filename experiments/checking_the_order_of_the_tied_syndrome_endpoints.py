"""Independently count common orders of unordered paths with tied ends."""
from itertools import combinations, permutations, product
from random import Random

import numpy as np

from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import infer, Refusal
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift
from reading_the_repeated_tensor_incidence_on_two_permuted_shores import Unordered
from check_two_shore_relabellings_of_a_protected_regular_bit import restore


def path(nums):
    return (nums[:2],) + tuple((i,) for i in nums[2:-2]) + (nums[-2:],)


def allows(order, p):
    s = {k for g in p for k in g}
    u = tuple(i for i in order if i in s)
    return any(set(w[:2]) == set(p[0]) and set(w[-2:]) == set(p[-1]) and
               w[2:-2] == tuple(r[0] for r in p[1:-1]) for w in (u, u[::-1]))


def compare(n, paths):
    keys = set(range(n))
    real = {o for o in permutations(range(n)) if all(allows(o, p) for p in paths)}
    try:
        predicted = infer(paths, keys)
    except Refusal as e:
        return len(real), str(e)
    assert len(predicted) == len(real) and set(predicted) == real
    return len(real), 'certified'


def cover(n, paths):
    supports = [{x for g in p for x in g} for p in paths]
    return next((k - 1 for k in range(1, n + 1) if not all(
        any(s.issuperset(xs) for s in supports) for xs in combinations(range(n), k))), n)


def tied(j):
    all4 = tuple(combinations(range(6), 4))
    bridges = [v for v in all4 if {2, 3}.issubset(v) and v[1:3] == (2, 3)]
    take = [v for v in all4 if v not in bridges or v in bridges[:j]]
    return [path(v)[::1 - 2 * (i % 2)] for i, v in enumerate(take)]


def initial():
    for j in range(5):
        p = tied(j)
        result = compare(6, p)
        assert cover(6, p) == 3 + (j == 4)
        assert result == ((8, 'certified') if j else (16, 'uncertified internal ties'))
        print("bridges, cover, orders", j, cover(6, p), result)
    assert compare(6, [path((0, 1, 2, 3)), path((2, 3, 4, 5))]
                   ) == (112, 'disconnected path orientations')
    seven = [path(s)[::1 - 2 * (i % 2)] for i, s in enumerate(combinations(range(7), 6))]
    assert cover(7, seven) == 6 and compare(7, seven) == (8, 'certified')
    count = 0
    for n in range(4, 6):
        choices = [path(s) for k in range(4, n + 1) for s in combinations(range(n), k)]
        for bits in product(range(2), repeat=len(choices)):
            take = [p for p, v in zip(choices, bits) if v]
            if cover(n, take) >= 3:
                assert compare(n, take) == (8, 'certified')
                count += 1
    print("triple covers through five", count)


def supports(k):
    return ((0, 1, 2, 4, 5, 6, 7), (0, 1, 2, 3, 5, 6, 7), (0, 1, 2, 3, 4),
            (3, 4, 5, 6, 7)) + ((0, 1, 3, 4, 5, 6, 7), (2, 3, 4, 5, 6, 7))[:k]


def literal(rows, word):
    return bytearray(np.bitwise_xor.reduce(word[rows], axis=1))


def pin_costs(u, rows, address, mark):
    # Price every affine filling of the received core. This is a lower
    # bound on the full cost. Verify all zero-padded extensions explicitly.
    free = sorted({1 << i for term in set(u.normal.values())
                  for i in range(1, term.bit_length()) if term >> i & 1})
    assert 1 <= len(free) <= 2 and u.normal[mark] == u.marker > 1
    least = [len(rows) + 1] * 2
    for bits in product(range(2), repeat=len(free)):
        parameter = 1 + sum(x * b for x, b in zip(free, bits))
        w = np.zeros(len(rows), dtype=np.uint8)
        for j, term in u.normal.items():
            w[j] = (parameter & term).bit_count() % 2
        assert literal(rows, w) == address
        assert w[mark] == (parameter & u.marker).bit_count() % 2
        least[w[mark]] = min(least[w[mark]], int(w.sum()))
    return least


def source(sets):
    core = TernaryLift(8, [sum(1 << i for i in s) for s in sets], 9, 0)
    m = core.regular
    assert all(d == 3 for d in m.degrees)
    delta = core.regular_word(99)
    assert delta[m.marker] == 1 and not m.syndrome(delta)
    assert 8 * core.rep > 2 * m.t
    return core, m


def raw(k, dense):
    # XORing the two short checks with the forced parity of 012
    # keeps the source kernel while making every dense check a path.
    extra = ((1, 2, 3, 5), (0, 1, 2, 3, 5, 6)) if dense else ((0, 3, 5), (3, 5, 6))
    checks = supports(k) + extra
    supp = tuple(s for s in checks if len(s) >= 4)
    core, m = source(checks)
    canonical = np.array(m.rows, dtype=np.int32)
    n = m.size
    rng = Random(9919 + k)
    pc = np.array(rng.sample(range(n), n), dtype=np.int32)
    pr = np.array(rng.sample(range(n), n), dtype=np.int32)
    rows = np.sort(pc[canonical[pr]], axis=1)
    mark = int(pc[m.marker])
    wrong = int(pc[0])
    for bit in (0, 1):
        witness = np.zeros(n, dtype=np.uint8)
        witness[wrong] = 1 - bit
        witness[mark] = bit
        rhs = literal(rows, witness)
        u = Unordered(rows, rhs, mark)
        assert u.paths and len(u.big) == 8
        labels = sorted(u.big)
        # Do the inference before comparing to the printer's permutation.
        real = {o for o in permutations(labels) if all(allows(o, p) for p in u.paths)}
        try:
            predicted = infer(u.paths, u.big)
        except Refusal as exc:
            assert k == 0 and str(exc) == "uncertified internal ties"
            predicted = []
        assert len(real) == (8 if k else 16)
        if k:
            assert set(predicted) == real and len(predicted) == len(real)
        costs = pin_costs(u, rows, rhs, mark)
        # Cross-check all eight-source-bit homogeneous changes independently
        # of the acquired affine space. Taking the zero tails is attainable.
        checked = [n + 1, n + 1]
        for mask in range(256):
            if any(sum((mask >> x) & 1 for x in row) % 2 for row in checks):
                continue
            value = witness[pc] ^ np.frombuffer(core.regular_word(mask), dtype=np.uint8)
            p = value[m.marker]
            checked[p] = min(checked[p], int(value.sum()))
        assert checked == costs
        assert costs[bit] == 1 and 2 * m.t < costs[1 - bit] <= n
        assert costs[1 - bit] == ((1799, 2313, 2699), (2313, 2827, 3213))[dense][k]
        true_order = tuple(u.local[int(pc[i * core.rep])][0] for i in range(8))
        assert set(true_order) == u.big and true_order in real and true_order[::-1] in real
        assert witness[mark] != witness[wrong]
        actual = [{x for g in p for x in g} for p in u.paths]
        expected = [{true_order[i] for i in s} for s in supp]
        assert len(actual) == 2 * len(expected) and all(actual.count(s) == 2 for s in expected)
        assert cover(8, [path(v) for v in supp]) == 3 + (k == 2)

        # Supplied incidence certificates at the same two physical columns.
        assert restore(rows, rhs, mark, m, canonical, pr, pc) == literal(canonical, witness[pc])
        swapped = pc.copy()
        swapped[3], swapped[4] = pc[4], pc[3]
        for p, perm, why in ((wrong, pc, "invalid template"), (mark, swapped, "altered incidence")):
            try:
                restore(rows, rhs, p, m, canonical, pr, perm)
            except ValueError as exc:
                assert str(exc) == why
            else:
                raise AssertionError('unsupported pin or incidence')
        print('N, k, physical, bit, orders, certified, costs, t', n,
              k, mark, bit, len(real), len(predicted), costs, m.t)


def too_many(t):
    # 8*t labels. Both banks of 3*t ordinary labels are present on
    # every affine path. Only one label per designated pair occurs there.
    L = tuple(range(3 * t))
    R = tuple(range(5 * t, 8 * t))
    groups = tuple((3 * t + 2 * i, 3 * t + 2 * i + 1) for i in range(t))
    rows = []
    for i, g in enumerate(groups):
        for side in (0, 1):
            rows.append(path(L + tuple(h[side] for h in groups[:i]) + g))
            rows.append(path(g + tuple(h[side] for h in groups[i + 1:]) + R))
    for b in range(1 << (t - 1).bit_length()):
        for c in (0, 1):
            rows.append(path(L + tuple(h[c ^ ((b & i).bit_count() % 2)]
                        for i, h in enumerate(groups)) + R))
    assert len(rows) <= 8 * t and cover(8 * t, rows) == 3
    for choices in product((0, 1), repeat=t):
        order = L + tuple(v for h, tie in zip(groups, choices) for v in h[::1 - 2 * tie]) + R
        assert all(allows(order, p) and allows(order[::-1], p) for p in rows)
    try:
        infer(rows, set(range(8 * t)))
    except Refusal as exc:
        assert str(exc) == "uncertified internal ties"
    else:
        raise AssertionError("many independent ties")
    print("labels, paths, tested compatible orders", 8 * t, len(rows), 2 << t)


if __name__ == "__main__":
    initial()
    for k, dense in product(range(3), (False, True)):
        raw(k, dense)
    for t in (2, 3, 6, 9):
        too_many(t)
