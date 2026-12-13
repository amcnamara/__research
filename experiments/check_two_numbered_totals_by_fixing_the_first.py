"""Cross-check both demanded totals against shared placements, without a search."""
from collections import defaultdict
from itertools import product
from random import Random

from check_unreduced_offsets_at_thirteen_demand_units import collapse, image, residual
from shifted_interval_images_in_the_numbered_demand_plane import Plane
from split_order_five_clusters_for_one_weighted_count import Layout
from two_verified_totals_on_independent_token_intervals import family, survivors


def sections():
    fibers = defaultdict(set)
    for a, b, c in product(range(8), range(9), range(9)):
        fibers[a+b].add(a-b+c)
    for x in range(16):
        assert fibers[x] == set(range(max(-x, x-16), min(8+x, 22-x)+1))
    pts = {(x, y) for x in fibers for y in fibers[x]}
    targets = set(product((0, 15), (-4, 11)))
    assert not targets & pts
    d1 = {(0, -4), (15, 11)}
    d2 = targets - d1
    # Positive scaling and simultaneous negation do not change the comparison.
    sharp = []
    for p, q in product(range(14), range(-13, 14)):
        if not (p or q):
            continue
        values = {p*x+q*y for x, y in pts}
        lo, hi = min(values), max(values)
        interval = {(x, y) for x, y in targets if lo <= p*x+q*y <= hi}
        exact = {(x, y) for x, y in interval if p*x+q*y in values}
        assert interval == (d2 if 0 < q < 2*p else d1 if -7*p < 4*q < 0 else targets)
        if not exact:
            sharp.append((p, q))
    assert sharp == [(1, 13), (13, 1)]
    print('points, targets, exact comparison pairs', len(pts), len(targets), sharp)


def shuffled(rows, names, rng):
    out = {}
    for q, block in rows.items():
        tab = []
        for row in block:
            moved = {(names[k[0]],): -v for k, v in row.items() if k}
            moved[()] = sum(row.values())
            tab.append(moved)
        # Ten elementary shears in each field, unrelated to those in the other.
        for _ in range(10):
            i, j = rng.sample(range(len(tab)), 2)
            a = rng.randrange(1, q)
            for k, v in tab[j].items():
                tab[i][k] = tab[i].get(k, 0)+a*v
        rng.shuffle(tab)
        out[q] = tab
    return out


def positions(p, t, rows):
    found = []
    for a, b, c in product(range(8), range(9), range(9)):
        word = p.word(a, b, c)
        old = image(p, word)
        x, y = a+b, a-b+c
        for q, block in rows.items():
            err = tuple(residual(r, old) % q for r in block)
            assert err == (0, x % q, (y+4*(t+p.sign)) % q)
            if not any(err):
                p.controls(t, word, field_only=q)
        found.append((old, x, y))
    if t != p.sign:
        for q, counts in [(3, [6, 12, 14, 16, 14, 10]), (5, [4, 8, 8, 6])]:
            r = 8-q
            good = [(x, y-11) for _, x, y in found if x % q == (y-11) % q == 0]
            assert [sum((x+j*y) % r == 0 for x, y in good) for j in range(r)]+[
                sum(y % r == 0 for x, y in good)] == counts
            assert not any(x % r == y % r == 0 for x, y in good)
            print('sign, full field, live triples, by line', p.sign, q, len(good), counts)
    return found


def run(sign):
    rng = Random(221460+sign)
    p = Plane(1, sign, rng.randrange(10**6))
    base = p.sizes()
    for x, a, b, c in ((0, 0, 0, 7*sign), (15, 7, 8, 1+7*sign)):
        assert p.score(sign, p.word(a, b, c)) == base
        print('original sign, totals, clauses', sign, x, 7*sign, base[1])
    layout = Layout(base[-1])
    names = {j: layout.place(j-1) for j in p.ids}
    tags = tuple(names.values())
    for t in (0, 1):
        rows = collapse(p, t)
        pts = positions(p, t, rows)
        fields = shuffled(p.numbered(t, {}), names, rng)
        outcomes = []
        for flip in range(32):
            groups = [(tuple((tags[i], int(p.mask[i] < 0) ^ ((flip >> j) & 1)) for i in pool), d)
                      for j, (pool, d) in enumerate(zip(p.pools, p.widths, strict=True))]
            rng.shuffle(groups)
            ids = rng.sample(tags, len(tags))
            (u, v), = family(fields, ids, groups)
            ix = {j: k for k, j in enumerate(ids)}
            orientation = 1-2*(flip & 1)
            # Confirm dependence only on counts and that the spare group drops out.
            for (w, _), slopes in zip((u, v), ((1, 1, 0, 0), (1, -1, 1, 0)), strict=True):
                for j, pool in enumerate(p.pools):
                    a, = {w[ix[tags[i]]]*(1 if p.mask[i] < 0 else -1) for i in pool}
                    if j < len(slopes):
                        assert a == orientation*slopes[j]
            # Compute raw totals at actual words. No centering for either prime.

            def totals(old):
                return tuple(sum(w[ix[names[j]]] for j in old if not old[j]) for w, _ in (u, v))
            x0, y0 = totals(pts[0][0])
            for (w, rhs), origin, target in zip((u, v), (x0, y0), (0, -4*(sign+t)), strict=True):
                copied = sum(max(0, -a) for a in w)
                assert all((origin+orientation*target+copied) % q == rhs[q] for q in (3, 5))
            for old, x, y in pts:
                assert totals(old) == (x0+orientation*x, y0+orientation*y)
            table = {}
            for s, h in ((1, 0), (0, 1), (1, -1), (1, 1)):
                w = tuple(s*i+h*j for i, j in zip(u[0], v[0], strict=True))
                vals = {s*(x0+orientation*x)+h*(y0+orientation*y) for old, x, y in pts}
                assert len(vals) == max(vals)-min(vals)+1
                table[w] = vals

            def canonical(z):
                return {((x-x0)*orientation, (y-y0)*orientation) for x, y in z}
            allpairs, minus, plus, both = map(canonical, survivors(u, v, table.__getitem__))
            direct = {(x, y) for _, x, y in pts if x % 15 == (y+4*(t+sign)) % 15 == 0}
            assert direct == both
            if sign != t:
                assert allpairs == set(product((0, 15), (-4, 11)))
                assert minus == {(0, -4), (15, 11)} and plus == allpairs-minus and not both
            else:
                assert both == {(0, 7*sign), (15, 7*sign)}
            outcomes.append(tuple(map(len, (allpairs, minus, plus, both))))
        print('sites, clauses, sign, trial, orientations, counts',
              p.n, base[1], sign, t, len(outcomes), set(outcomes))


if __name__ == '__main__':
    sections()
    run(0)
    run(1)
