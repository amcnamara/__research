"""Recover the joint old zero sets from scrambled blocks and incomplete pad tags."""
from collections import Counter
from random import Random

from check_old_demand_zeros_without_any_internal_block_order import encoder
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, units
from old_zero_sets_from_full_block_images_of_demand_evaluations import (
    recover as quotient, joint_zeros)
from recovering_evaluation_positions_from_unordered_demand_pads import (
    anchor_rank, directions, puncture, recover, restrict, shorten)


def composite(q, rows, coeffs):
    return tuple(sum(x*y for x, y in zip(c, coeffs)) % q for c in zip(*rows))


def arm(q, d, K, r):
    m, k = 8, 7 if d == 19 else 10
    n = m*d
    off = tuple(range((d+3)//2, d) if q == 3 else range(3, (d+3)//2))
    anchor = tuple(range((12 if d == 19 else 18), (19 if d == 19 else 25))
                   if q == 3 else range(3, 10))
    assert set(anchor) <= set(off) and directions(q, anchor)
    rng = Random(20658+d+q)
    lo = Layer(q, d, units(m)[1:4], k)
    hi = Layer(q, d, units(m)[4:], K+1)
    W = ([units(n)[m*i] for i in range(d)]+lo.generate([lo.vector(1)]*d)
         + hi.generate([hi.vector(rng.randrange(1, q**4)) for _ in range(d)])[:K*4+r])
    old = [(1, 0, -1)+(0,)*(d-3), (0, 1, -1)+(0,)*(d-3),
           (0,)*3+tuple(int(i not in off) for i in range(3, d))]
    rep = [tuple(z for x in w for z in (x,)*m) for w in old]
    private = encoder(q, d, m, True)
    order = rng.sample(range(d), d)

    def hide(row):
        return restrict(private(row), m, order)

    H = basis(q, map(hide, W+rep), n)
    inv = {j: i for i, j in enumerate(order)}
    seed = {inv[j]: j for j in anchor}
    blanks = [inv[i] for i in off if i not in anchor][:K-3]
    rng.shuffle(blanks)
    solved = recover(q, H, d, m, 1, 3, k, off, seed, blanks)
    assert solved.top_rows == 4*K+r
    assert solved.public_to_physical == tuple(inv[i] for i in range(d))
    assert len(solved.trials) == d-len(seed)
    hist = Counter()
    for site, tests in solved.trials:
        assert len(tests) == d-len(seed)
        for guess, rank in tests:
            hist[order[site] == guess, rank] += 1
            assert rank == (8 if order[site] == guess else 4)

    # With just two labelled anchors after shortening, the three
    # complete degrees interpolate all three blocks independently.
    polys = tuple(Layer(q, d, units(4), 3).polynomial_rows())
    weak = anchor[:2]
    observed = tuple(inv[i] for i in weak)+(inv[0],)
    constraints = puncture(q, shorten(q, H, m, d, blanks), m, observed)
    assert not constraints
    for guess in range(d):
        if guess not in weak:
            assert anchor_rank(q, m, 4, polys, weak+(guess,), constraints) == m
    if blanks:
        for bad in (blanks[:-1], blanks+[inv[next(i for i in off
                                                  if i not in anchor and inv[i] not in blanks)]]):
            try:
                recover(q, H, d, m, 1, 3, k, off, seed, bad)
            except ValueError as e:
                assert "wrong reservoir" in str(e)
            else:
                raise AssertionError("accepted wrong count")
    print("prime", q, "blocks", d, "upper rows", solved.top_rows,
          "reservoir", blanks, "ranks", hist, "two-label ties", d-2)
    restored = tuple(map(solved.reorder, H))
    projection = quotient(q, restored, d, m, 1, 3, k, off)
    words = []
    for x in ((1, 1, 1), (0, 0, 1), (1, 0, 1), (2, 1, 0)):
        w = composite(q, W+rep, [rng.randrange(q) for _ in W]+list(x))
        words.append((solved.reorder(hide(w)), composite(q, old, x)))
    return projection, words


if __name__ == "__main__":
    for args in ((19, 3, 1), (25, 5, 0), (25, 5, 3)):
        left, A = arm(3, *args)
        right, B = arm(5, *args)
        profiles = Counter()
        for a, x in A:
            for b, y in B:
                answer = joint_zeros({3: left, 5: right}, {3: a, 5: b})
                assert answer == tuple(j for j, (u, v) in enumerate(zip(x, y)) if not u and not v)
                profiles[len(answer)] += 1
        assert profiles[0] and profiles[1]
        print("joint old zero counts", profiles)
