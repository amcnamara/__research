"""Exact tests of the affine gap images on a measured tape. No SVD tolerance."""
from collections import Counter
from fractions import Fraction as F
from random import Random

from compressing_cubic_crossings_by_their_actions_on_prefixes import (
    contribution, live_mask, low, syndrome,
)
from fair_selector_mass_on_the_cubic_graph import cubic, linear, run
from sidon_interfaces import multiply, rank


def gap(g, h, i, j, a):
    """Use all gap flags. Compute a translate and the full suffix affine hull.

    Never condition the projector on a guard value. The prefix control row a
    is fixed, the later record is free. The origin includes all constant guards.
    """
    def value(flags):
        return linear(h, flags) ^ contribution(g, h, i, syndrome(g, i, flags), a)

    origin = value(0)
    cols = [value(1 << q) ^ origin for q in range(i, len(g))]
    directions = cols[:j-i]
    live = 0
    for q in reversed(range(j, len(g))):
        mask, bit = g[q]
        if bit or (mask & live):
            live |= 1 << q
    proj = [cols[q-i] for q in range(j, len(g)) if live >> q & 1]
    order = rank(directions)
    return origin, directions, cols[j-i:], rank(proj + directions) - order


def span(words):
    ans = {0}
    for v in words:
        ans |= {w ^ v for w in ans}
    return ans


def test_hull():
    rng = Random(1530)
    checks = strict = 0
    for m in range(3, 10):
        for _ in range(50):
            i, j = sorted(rng.sample(range(m+1), 2))
            g = [(rng.randrange(1 << m) & ~low(q+1), rng.randrange(2))
                 for q in range(m)]
            h = [rng.randrange(64) for _ in g]
            a = rng.randrange(1 << i)
            c, d, e, r = gap(g, h, i, j, a)
            image = span(d)
            coords = set()
            for z in range(1 << (m-j)):
                tail = run(g, z << j)[0]
                u = linear(e, tail >> j)
                coords.add(min(u ^ v for v in image))
                for w in range(1 << (j-i)):
                    flags = tail | w << i
                    y = linear(h, flags) ^ contribution(g, h, i, syndrome(g, i, flags), a)
                    assert y == c ^ u ^ linear(d, w)
                    checks += 1
            assert rank(list(image) + list(coords)) == r + rank(d)
            strict += len(coords) < 1 << r
    assert strict
    print("350 full suffix hulls, gap completions", checks, "strict hulls", strict)


def family(r, turned):
    """K=F[gamma], gamma^2=gamma+beta. Two copies using 1 and gamma."""
    f = {5: 37, 6: 67, 7: 131, 8: 283}[r]
    field = range(1 << r)

    def mul(x, y):
        return multiply(x, y, r, f)

    beta = min(set(field) - {mul(x, x) ^ x for x in field} - {1})

    def kmul(x, y):
        a, b = x & low(r), x >> r
        c, d = y & low(r), y >> r
        bd = mul(b, d)
        return (mul(b, c) ^ mul(a, d) ^ bd) << r | (mul(a, c) ^ mul(bd, beta))

    k = 2*r

    def accepted(label):
        x = label & low(k)
        return kmul(x, kmul(x, x)) == label >> k

    banks = []
    for scale in (1, 1 << r):
        cube = kmul(scale, kmul(scale, scale))
        banks.append([kmul(scale, 1 << u) for u in range(r)]
                     + [kmul(cube, 1 << u) << k for u in range(r)])
    assert rank(banks[0] + banks[1]) == 2*k

    i, j = 4*k+1, 5*k+1
    # Every old guard uses the last gap bit. Its column is compensated
    # once per chart, leaving the effective gap directions unchanged.
    last, marker = 1 << (j-1), 1 << r
    pad = (2*marker, marker)
    g = [(last, 0)]
    h = [banks[0][r]]
    for chart in range(2):
        g += [(last | (1 << (j+u)) | (int(chart and u == r) << (j+k)),
               int(chart == 0 and u == r+1))
              for u in range(k)]
        g += [(last | (1 << (i+u)), 0) for u in range(k)]
        d = banks[chart ^ turned].copy()
        # The representative row has first bit one, even for a label
        # whose actual tape starts with zero.
        d[-1] ^= linear(banks[chart], low(k)) ^ h[0]
        h += banks[chart] + d
    g += [(0, 1)]*(2*k+1)
    h += [0]*(2*k+1)
    assert len(g) == len(h) == j+k+1
    assert live_mask(g, h) == low(len(g))
    assert all(h[:i]) and all(mask & last for mask, _ in g[:i])

    def row(chart):
        return low(2*k) << (1+2*k*chart)

    words = {}
    for chart in range(2):
        for t in cubic(r):
            z = row(chart) | ((t ^ pad[chart]) | chart << k) << j
            alt = z | 1 | low(k) << i
            good, bad = run(g, z)[0], run(g, alt)[0]
            y = linear(h, good)
            assert y == linear(banks[chart], t) and accepted(y)
            assert not accepted(linear(h, bad))
            words[chart, t] = (z, alt, good, bad, y)

    labels = Counter(w[-1] for w in words.values())
    assert labels[0] == 2 and len(labels) == 2*(1 << r)-1
    assert rank(labels) == 4*r
    # The parent rank cap is two. Prefix and suffix basis supports certify
    # orthogonality, hence the two largest squared weights at each cut.
    sigma = F(3, 4)**2/16
    for cut in range(1, j):
        prefixes = set()
        suffixes = set()
        for (chart, t), (z, alt, good, bad, _) in words.items():
            for u, tape in enumerate((z, alt)):
                prefixes.add((tape & low(cut), u, chart if cut > 1 else 0))
                suffixes.add((tape >> cut, u, chart, t))
        assert len(prefixes) == (2 if cut == 1 else 4)
        assert len({a for a, *_ in prefixes}) == len(prefixes)
        assert len({s for s, *_ in suffixes}) == 2*len(words)
        # The truncation has weights 1/4,3/4 at cut one. Later only
        # the two rejected branches of mass 3/8 remain before J.
        right = Counter()
        for _, _, good, bad, _ in words.values():
            for flags, mass in ((bad, 3), (good, int(cut == 1))):
                right[syndrome(g, cut, flags), linear(h, flags & ~low(cut))] += mass
        for z, alt, good, bad, y in words.values():
            s = syndrome(g, cut, good)
            total = sum(n for (a, _), n in right.items() if a == s)
            num = right[s, linear(h, good & ~low(cut))]
            assert (F(num, total) if total else 0) <= sigma
            if cut >= i:
                usable = {c for c in range(2)
                          if contribution(g, h, cut, s, row(c) | 1 | low(cut-i) << i)
                          == linear(h, good & low(cut))}
                assert bool(usable) == (cut == i)
                if cut == i:
                    assert usable == {z >> (j+k)}

    # At J the helper bit is on the right, the branch flag no longer is.
    # Each chart now has a product across this cut. Every right sum is zero.
    assert not any(h[j:])
    names = {syndrome(g, j, w[2]) for w in words.values()}
    assert len(names) == len(words)
    for c in range(2):
        origin, d, e, quotient = gap(g, h, i, j, row(c) | 1)
        assert origin == (1-c)*banks[c][r+1]
        assert rank(d) == k and quotient == r*2*turned
        assert e == banks[c] + [c*banks[c][r]]
        if c and not turned:
            # If the first site were ignored (as on actual accepted words)
            # one spurious bit of translated-image variation would remain.
            wrong = h.copy()
            wrong[i-1] ^= h[0]
            assert gap(g, wrong, i, j, row(c) | 1)[3] == 1
        # Test both positive-leverage rows against all actual suffix names,
        # including the opposite chart. Also compare every hypothetical gap.
        image = span(d)
        ids, compatible = set(), set()
        for chart in range(2):
            for t in cubic(r):
                suffix = (t ^ pad[chart]) | chart << k
                base = origin ^ linear(e, suffix)
                name = min(u ^ base for u in image)
                ids.add(name)
                if c == chart:
                    compatible.add(name)
                if r == 5:
                    for x in range(1 << k):
                        z = row(c) | 1 | x << i | suffix << j
                        assert linear(h, run(g, z)[0]) == base ^ linear(d, x)
        assert len(compatible) == 1 << (turned*r)
        assert len(ids) == 1 << (turned*(r+1))
    print("subfield", r, "outside", bool(turned), "cuts", i, j,
          "actions", len(names), "labels", len(labels),
          "compatible", len(compatible), "retained", len(ids), "full cube", 1 << quotient)
    return g, [v[:2] for v in words.values()], labels


def first_test(r):
    """Initial one-row retained comparison before the full-cube test."""
    b, k, d = 2*r, 4*r, 3*r
    i, j = k+2, k+2+d
    labels = sorted(x for x in cubic(b) if x & low(b) < 1 << r)
    g = ([(1 << j, 0)]*2 +
         [(low(d) << i | 1 << (j+w), 0) for w in range(k)] + [(0, 1)]*(d+k))
    good = [run(g, low(k) << 2 | t << j)[0] for t in labels]
    bad = [run(g, low(j) | t << j)[0] for t in labels]
    for outside in range(2):
        basis = [1 << x for x in range(k) if x >= b or x//r == outside]
        basis[-1] = ambient = sum(basis)
        h = [1 << r]*2 + [1 << x for x in range(k)] + [v ^ low(k) for v in basis] + [0]*k
        assert [linear(h, x) for x in good] == labels
        assert all(linear(h, x) not in cubic(b) for x in bad)
        for a in range(1, j):
            right = {(syndrome(g, a, x), linear(h, x & ~low(a))) for x in bad}
            for x in good:
                s = syndrome(g, a, x)
                assert (s, linear(h, x & ~low(a))) not in right
                if a >= i:
                    old = contribution(g, h, a, s, low(a))
                    assert (old == linear(h, x & low(a))) == (a == i)
        ids = {t & ~ambient for t in labels}
        assert len(ids) == 1 << (r*outside)
        assert len({syndrome(g, j, x) for x in good}) == 1 << r
        print("pilot", r, "outside", bool(outside), i, j, len(labels), len(ids))


if __name__ == "__main__":
    first_test(2)
    first_test(4)
    test_hull()
    for r in range(5, 9):
        assert family(r, 0) == family(r, 1)
