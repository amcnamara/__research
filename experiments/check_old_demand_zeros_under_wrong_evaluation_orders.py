"""Both ordered checks and received blocks with no labelled pad."""
from itertools import product
from random import Random

from check_old_demand_zeros_without_any_internal_block_order import encoder
from check_reindexed_demand_positions_from_a_shortened_pad_set import composite
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, units
from old_demand_zeros_from_a_reservoir_without_order import locate, recover, seed_labels
from old_zero_sets_from_full_block_images_of_demand_evaluations import (
    images, joint_zeros, recover as ordered, span)
from recovering_evaluation_positions_from_unordered_demand_pads import restrict

D, M, K, LOWER = 27, 7, 4, 10
GRAPH = (15, 16, 17)
PADS3 = (0, 1, 2, 3, 4, 5, 9, 10, 11, 24, 25, 26)
PADS5 = tuple(i for i in range(D) if i not in PADS3+GRAPH)
DIMS = D, M, 1, 3, LOWER


def arm(q):
    n = D*M
    rng = Random(81703+q)
    pads = PADS3 if q == 3 else PADS5
    lo = Layer(q, D, units(M)[1:4], LOWER)
    hi = Layer(q, D, units(M)[4:], K+1)

    ternary = Layer(3, D, units(3), 1)

    def cube(j):
        a = ternary.vector(j)
        return sum(x*3**i for i, x in enumerate(ternary.mul(ternary.mul(a, a), a)))

    old = [tuple((i == j)-(i == GRAPH[-1]) for i in range(D)) for j in GRAPH[:-1]]
    old.append(tuple(int(i not in pads and i not in GRAPH) for i in range(D)))
    rep = [tuple(z for x in w for z in (x,)*M) for w in old]
    W = ([units(n)[M*i] for i in range(D)]+lo.generate([lo.vector(1)]*D)
         +hi.generate([hi.vector(rng.randrange(1, q**3)) for _ in range(D)])[:K*3+1])
    recode = encoder(q, D, M, True)
    # The true permutation is shared. Interlace the pad sets, and put the
    # first successful trials near the front for a bounded test runtime.
    lanes = iter(i for pair in zip(PADS3, PADS5) for i in pair)
    weave = [i if i in GRAPH else next(lanes) for i in range(D)]
    mix = [cube(i) if i in PADS3 else i for i in range(D)]
    mix[9], mix[10] = mix[10], mix[9]
    order = [mix[i] for i in weave]
    physical = tuple(i for i in range(D) if order[i] in pads)
    assert physical != pads

    def hide(w):
        return restrict(recode(w), M, order)

    H = basis(q, map(hide, W+rep), n)
    reservoir = [weave.index(i) for i in ((26, 25, 24, 11, 9) if q == 3
                                           else (23, 22, 21, 20, 19))]
    got = recover(q, H, *DIMS, pads, reservoir)
    assert (got.attempts, got.layout.top_rows) == ((2 if q == 3 else 1), 13)
    assert got.physical_zero_pads == physical
    anchors = {got.layout.public_to_physical[i] for i in seed_labels(q, pads)}
    assert len(anchors.intersection(reservoir)) == (0 if q == 3 else 1)
    assert locate(q, H, *DIMS, physical) == (13, physical)
    assert locate(q, H, *DIMS, physical[:5]) == (13, physical)
    print(q, "reservoir", reservoir, "attempts", got.attempts,
          "recovered pads", physical, "images", got.quotient.image_dimensions)
    inverse = tuple(order.index(j) for j in range(D))
    if q == 3:
        assert tuple(order[j] for j in got.layout.public_to_physical) == tuple(map(cube, range(D)))
        genuine = ordered(q, [restrict(h, M, inverse) for h in H], *DIMS, pads)
        assert len(genuine.new) == len(got.quotient.new) == len(W) == 70
        wrong = list(inverse)
        wrong[0], wrong[1] = wrong[1], wrong[0]
        wrong_H = [restrict(h, M, wrong) for h in H]
        low, high = [images(q, wrong_H, D, M, 3, count)[1] for count in (30, 13)]
        bad = span(q, low+high, n)
        shifted = [restrict(w, M, tuple(wrong.index(i) for i in range(D))) for w in bad]
        print("wrong image", len(bad), "target", len(W))
        assert len(bad) < len(W) and span(q, shifted+list(map(hide, W)), n) == span(q, map(hide, W), n)
    else:
        assert got.layout.public_to_physical == inverse
    scales = [None]*D
    words = []
    moved = 0
    for x in product(range(q), repeat=3):
        w = hide(composite(q, W+rep, [rng.randrange(q) for _ in W]+list(x)))
        truth = restrict(composite(q, old, x), 1, order)
        projected = got.project(w)
        if q == 3:
            other = genuine.project(restrict(w, M, inverse))
            assert [bool(other[order[i]]) for i in range(D)] == list(map(bool, truth))
            public = got.quotient.project(got.layout.reorder(w))
            moved += any(bool(public[i]) != bool(truth[i]) for i in GRAPH)
        for i, (a, b) in enumerate(zip(truth, projected)):
            if a:
                ratio = b*pow(a, -1, q) % q
                assert ratio and scales[i] in (None, ratio)
                scales[i] = ratio
            else:
                assert not b
        words.append((w, truth))
    print(q, "wrong graph support before returning to physical coordinates", moved)
    assert bool(moved) == (q == 3)
    return got, words


if __name__ == "__main__":
    left, A = arm(3)
    right, B = arm(5)
    covers = 0
    for (a, x), (b, y) in product(A, B):
        decoded = joint_zeros({3: left, 5: right}, {3: a, 5: b})
        truth = tuple(i for i in range(D) if not x[i] and not y[i])
        assert decoded == truth
        covers += not decoded
    assert covers == 1456
    print("old masks", len(A)*len(B), "covers", covers)
