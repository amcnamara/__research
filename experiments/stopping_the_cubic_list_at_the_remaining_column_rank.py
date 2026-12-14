"""Recompute the affine slice at every retained physical setting."""
from collections import Counter, defaultdict
from math import comb
from random import Random

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run, sliced, successful
from paired_decoder_columns_with_interleaved_permissions import pack, labels
from sidon_interfaces import rank
from two_bases_that_lose_short_cubic_directions import instance, pivots


def layer(g, c, mask, w):
    """Set physical flags on 'mask' to w; keep the surviving order."""
    rest = ((1 << len(g))-1) ^ mask
    return ([(pack(rest, h), b ^ ((h & w).bit_count() & 1))
             for i, (h, b) in enumerate(g) if rest >> i & 1],
            [v for i, v in enumerate(c) if rest >> i & 1])


def check(g, c, tests, b, cutoff, offset, q, t):
    s = cubic(b)
    target = {x ^ offset for x in s}
    accepted = dict(successful(g, tests, c, target))
    active = [(g, 0, {z: [(z, x, enabled, label)] for z, (x, enabled, label) in accepted.items()})]
    total, discarded, W = len(accepted), Counter(), 1
    depth = 0
    while rank(c) > cutoff and active:
        take = pivots(c)
        r = len(take)
        mask = sum(1 << i for i in take)
        rest = ((1 << len(c))-1) ^ mask
        assert r == rank(c)
        assert len(active) <= W
        ratio = 1 << (len(g)-len(c))
        after = []
        loss = Counter()
        for local, shift, words_by_tape in active:
            cache, by = {}, defaultdict(lambda: defaultdict(list))
            for z, uses in words_by_tape.items():
                other = z & rest
                if other not in cache:
                    add, effective = sliced(local, c, mask, other)
                    assert rank(effective) == r
                    cache[other] = add, effective, labels(target, add ^ shift, effective, q)
                add, effective, keep = cache[other]
                x, e = run(local, z)
                out = linear(c, x) ^ shift
                assert out == (linear(effective, pack(mask, x)) ^ add ^ shift)
                assert len(uses) <= ratio
                assert all(x0 == x and e0 == e and y == out for _, x0, e0, y in uses)
                if out not in keep:
                    loss["list"] += len(uses)
                elif (e & mask).bit_count() >= t:
                    loss["enabled"] += len(uses)
                else:
                    u, residual = x & mask, pack(rest, z)
                    assert u.bit_count() < t
                    by[u][residual].extend((original, pack(rest, x0), pack(rest, e0), y)
                                           for original, x0, e0, y in uses)
            for u, zmap in by.items():
                new_g, new_c = layer(local, c, mask, u)
                assert new_c == [v for i, v in enumerate(c) if i not in take]
                after.append((new_g, shift ^ linear(c, u), zmap))
        L = sum(comb(r, j) for j in range(q)) + 2*sum(comb(r, j) for j in range(1, 2*q+1))
        assert loss['list'] << q <= W*r << len(g)
        assert loss['enabled'] << t <= W*L << len(g)
        W *= sum(comb(r, j) for j in range(t))
        assert len(after) <= W
        discarded.update(loss)
        depth += 1
        c = [v for i, v in enumerate(c) if i not in take]
        active = after
    labels_left = set()
    all_tapes = set()
    for local, shift, zmap in active:
        actual = {linear(c, x) ^ shift for x in range(1 << len(c))} & target
        assert len(actual)*(len(actual)-1) <= 2*((1 << rank(c))-1)
        labels_left.update(actual)
        for z, uses in zmap.items():
            x, e = run(local, z)
            for original, x0, e0, y in uses:
                assert (x0, e0) == (x, e) and y in actual and y == shift ^ linear(c, x)
                assert original not in all_tapes
                all_tapes.add(original)
    assert len(labels_left) <= W << (rank(c)//2+2)
    assert len(all_tapes)+sum(discarded.values()) == total
    return depth, discarded, len(all_tapes)


def literal():
    rng = Random(121761)
    loss, depths = Counter(), Counter()
    kept = 0
    for j in range(96):
        b = 2+(j % 3 != 0)
        m = 8+(j % 5)
        g = [(rng.randrange(1 << (m-1-i)) << (i+1), rng.randrange(2)) for i in range(m)]
        c = [rng.randrange(1 << (2*b)) for _ in range(m)]
        tests = [(rng.randrange(1 << m), rng.randrange(2)) for _ in range(j % 3)]
        d, l, n = check(g, c, tests, b, 1, rng.randrange(1 << (2*b)), 1, 2+j%4)
        depths[d] += 1
        loss.update(l)
        kept += n
    print("literal cases by depth, losses, retained", depths, loss, kept)
    assert max(depths) >= 3 and len(loss) == 2 and kept
    g, c = instance(4)
    print("crossed", check(g, c, [], 2, 1, 0, 1, 3))


def rate():
    # lambda = 1/2, theta = 3/4, beta = 1/8. Integer arithmetic on bit lengths.
    b = 1 << 512
    m = b*512//18
    U = 1+(2*b).bit_length()
    depth = m//(3*b//2)
    Q = 1 << 65
    q = Q
    fees = 0
    for _ in range(depth):
        fees += 4*U*U*q
        q *= 1+4*U*U
        assert q-Q == fees
    list_log = fees+3*b//4+2
    assert list_log < 7*b//8
    assert (m+depth).bit_length() <= Q-(1 << 64)
    print("large exponents only, depth, U, fee bits, ambient log2 b", depth, U, fees.bit_length(), 512)


if __name__ == "__main__":
    literal()
    rate()
