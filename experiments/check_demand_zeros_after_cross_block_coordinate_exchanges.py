"""Compare an invisible free exchange, a live exchange and a fully masked K4."""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_old_demand_zeros_without_any_internal_block_order import triangle
from check_reindexed_demand_positions_from_a_shortened_pad_set import composite
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, units
from old_zero_sets_from_full_block_images_of_demand_evaluations import recover as ordered
from recovering_evaluation_positions_from_unordered_demand_pads import directions
from restoring_graph_blocks_from_numbered_pad_measurements import private_rows, recover


def boundary(q):
    """The earlier 19-block triangle is too short for the pad interpolation proof."""
    d, m, n = 19, 8, 152
    pads = tuple(range(11, 19) if q == 3 else range(3, 11))
    out, _ = triangle(q, False)
    H = basis(q, (h[:n] for _, h in out.pivots), n)
    off = tuple(i for i in range(n) if i//m not in pads)
    for a, b in ((0, 1), (0, 8)):
        perm = list(range(n))
        perm[a], perm[b] = b, a
        J = tuple(tuple(h[j] for j in perm) for h in H)
        W = basis(q, (tuple(h[i] for i in off) for h in J), len(off))
        L = private_rows(q, W, m)
        assert len(W) == 14 and len(L) == 11

        def normalize(col):
            c = [v[col] for v in W]
            f = pow(next(x for x in c if x), -1, q)
            return tuple(a*f % q for a in c)

        cols = {j: normalize(i) for i, j in enumerate(off) if not any(h[i] for h in L)}
        assert sorted(Counter(cols.values()).values()) == [7, 7, 7, 56]
        first = sorted(j for j in cols if cols[j] == cols[b])
        assert first == (list(range(7)) if b == 1 else list(range(1, 7))+[8])
        try:
            ordered(q, J, d, m, 1, 3, 7, pads)
            assert b == 1
        except ValueError as ex:
            assert b == 8 and str(ex) == "unexpected image dimension"
        try:
            recover(q, J, d, m, 1, 3, 7, {i: range(i*m, (i+1)*m) for i in pads})
        except ValueError as ex:
            assert str(ex) == "projections disagree on the intersection"
        else:
            raise AssertionError("small triangular chart unexpectedly passed")
        print(q, "swap", a, b, "shortened first class", first, "small chart refused")


def arm(q, free, partial):
    d, m, s1, k, K = 28+2*partial, 10, 4, 6, 6
    n = d*m
    middle = (6+d)//2
    p = range(6, middle) if q == 3 else range(middle, d)
    assert directions(q, p[:11])
    private = units(m)[0] if free else (1,)*6+(-1,)*4
    low = Layer(q, d, units(m)[1:5], k)
    high = Layer(q, d, units(m)[5:], K)
    rng = Random(54013+q)
    W = ([(0,)*(i*m)+private+(0,)*((d-i-1)*m) for i in range(d)]
         + low.generate([low.vector(1)]*d)
         + high.generate([high.vector(rng.randrange(1, q**5)) for _ in range(d)]))
    graph = tuple(combinations(range(4), 2))
    old = [tuple((i == v)-(j == v) for i, j in graph)+(0,)*(d-6) for v in range(1, 4)]
    old += [tuple(int(i >= 6 and i not in p) for i in range(d))]
    P = [tuple(x for x in w for _ in range(m)) for w in old]
    order = rng.sample(range(n), n)
    signs = [rng.choice((1, -1)) for _ in range(n)]

    def hide(w):
        return tuple(w[i]*x % q for i, x in zip(order, signs))

    H = basis(q, map(hide, W+P), n)
    actual = {i: {a for a, j in enumerate(order) if j//m == i} for i in range(d)}
    pads = {i: tuple(sorted(actual[i])) for i in p[:11]}
    got = recover(q, H, d, m, 1, s1, k, pads, triple_first=True)
    assert (got.private_dimension, got.old_dimension) == (d-11, 4)
    assert {i for i in range(d) if got.terms[i] is None} == set(p)
    assert sorted(j for r in got.named for j in r) == list(range(n))
    misplaced = {j for i in range(d) for j in got.named[i] if j not in actual[i]}
    assert bool(misplaced) == free
    assert all(order[j] % m == 0 and order[j]//m not in p for j in misplaced)
    assert set(got.methods) == ({"pair", "triangle"} if free else {"single", "pair", "triangle"})
    print(q, "free", free, "wrong private slots", len(misplaced), Counter(got.methods))
    if free:
        i, j = [order.index(b*m) for b in (0, 1)]
        assert all(h[i] == h[j] == 0 for h in H)
        # Swapping these across true graph blocks preserves every check.
    observed = []
    scales = [None]*d
    for x in product(range(q), repeat=4):
        given = hide(composite(q, W+P, [rng.randrange(q) for _ in W]+list(x)))
        measured = got.project(given)
        truth = composite(q, old, x)
        if free:
            swapped = list(given)
            swapped[i], swapped[j] = given[j], given[i]
            assert got.project(swapped) == measured
        for r, (a, b) in enumerate(zip(truth, measured)):
            if a:
                c = b*pow(a, -1, q) % q
                assert c and scales[r] in (None, c)
                scales[r] = c
            else:
                assert not b
        observed.append((measured, truth))
    return observed


def paired(free, partial=False):
    A, B = (arm(q, free, partial) for q in (3, 5))
    covers = disagreements = 0
    for (x, a), (y, b) in product(A, B):
        seen = tuple(i for i in range(len(x)) if not x[i] and not y[i])
        truth = tuple(i for i in range(len(a)) if not a[i] and not b[i])
        assert seen == truth
        covers += not seen
        swapped = y[1:2]+y[:1]+y[2:]
        disagreements += bool(seen) != any(not u and not v for u, v in zip(x, swapped))
    # One vertex color fixed at the origin, two nonzero padding scalars.
    assert covers == 14*13*12*2*4 and disagreements
    print("joint", len(A)*len(B), "covered", covers, "wrong correspondence", disagreements)


if __name__ == "__main__":
    for q in (3, 5):
        boundary(q)
    for free in (False, True):
        paired(free)
    paired(False, True)
