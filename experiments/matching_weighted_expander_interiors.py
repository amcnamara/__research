"""Exact controls for the indexed matching in two joined Margulis regions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random

from sampler_local_views import joined_edges, mgg_edges


def generators(side):
    maps = [[], [], [], []]
    for site in range(side * side):
        x, y = divmod(site, side)
        for j in (0, 1):
            maps[j].append(((x + 2*y + j) % side) * side + y)
            maps[2+j].append(x * side + (y + 2*x + j) % side)
    return maps


def orbit_control(perm, marked, period):
    """Check the separation of every two consecutive endpoints, including wraparound."""
    unseen = set(range(len(perm)))
    whole = intervals = 0
    while unseen:
        start = next(iter(unseen))
        v, seq = start, []
        while v in unseen:
            unseen.remove(v)
            seq.append(v)
            v = perm[v]
        assert v == start and len(seq) % period == 0
        hits = [i for i, site in enumerate(seq) if site in marked]
        assert len(hits)*period <= len(seq)
        if hits:
            assert min(b-a for a, b in zip(hits, hits[1:]+[hits[0]+len(seq)])) >= period
        whole += 1
        if len(perm) <= 64**2:
            flags = [int(site in marked) for site in seq] * 2
            sums = [0]
            for flag in flags:
                sums.append(sums[-1]+flag)
            for i in range(len(seq)):
                for size in range(1, len(seq)):
                    assert period * (sums[i+size]-sums[i]) <= size + period
                    intervals += 1
    return whole, intervals


def scalar_bounds():
    lower = F(37, 40)
    assert (8-lower)**2 > 50
    for density in (F(1, 16), F(1, 2)):
        assert lower*(1-density)-1/(64*density) > F(2, 5)
    for g in (8, 16, 32, 64):
        q = 64//g
        if g <= 16:
            bound = F(3, 4)*F(15, 16)*lower - (F(1, g)+F(1, q))/2
        else:
            bound = F(1, 2)*F(15, 16)*lower - F(1, g)
        assert bound > F(2, 5)


def torus_control(side):
    m = side**2
    marked = set(range(0, m, 64))
    g = gcd(side, 64)
    q = 64//g
    assert len(marked)*64 == m and side % g == side % q == 0
    maps = generators(side)
    printed = mgg_edges(side)
    assert Counter(printed) == Counter((u, v) for perm in maps
                                       for u, v in enumerate(perm) if u != v)
    joined = joined_edges(side)
    assert joined[:len(printed)] == printed
    assert joined[len(printed):2*len(printed)] == [(u+m, v+m) for u, v in printed]
    assert joined[2*len(printed):] == [(u, m+u) for u in sorted(marked)]
    for y in range(side):
        residues = {x % q for x in range(side) if x*side+y in marked}
        assert len(residues) == int(y % g == 0)
    vcounts = orbit_control(maps[3], marked, g)
    hcounts = orbit_control(maps[1], marked, q)

    rng = Random(side)
    masks = [set(), marked, set(range(m//2)), set(range(0, m, 2))]
    for divisor in (2, 4, 8, 16, 32, 64):
        masks.append(set(rng.sample(range(m), m//divisor)))
        masks.append(marked | set(rng.sample(range(m), m//(divisor+2))))
    cuts = []
    for mask in masks:
        d, hits = len(mask), len(mask & marked)
        assert 2*d <= m
        boundary = sum((u in mask) != (v in mask) for u, v in printed)
        for perm, period in ((maps[3], g), (maps[1], q)):
            cross = sum((u in mask) != (v in mask) for u, v in enumerate(perm))
            assert 2*period*hits <= 2*d+period*cross
        assert 5*(boundary-hits) >= 2*d
        cuts.append(boundary)

    checks = 0
    for index, a in enumerate(masks):
        other = (3*index+1) % len(masks)
        b = masks[other]
        for ra, rb in product((0, 1), repeat=2):
            new_matching_loss = sum(((u in a)^ra) != ((u in b)^rb) for u in marked)
            baseline = len(marked)*(ra != rb)
            gain = cuts[index]+cuts[other]+new_matching_loss-baseline
            assert 5*gain >= 2*(len(a)+len(b))
            checks += 1
    return vcounts[0]+hcounts[0], vcounts[1]+hcounts[1], len(masks), checks


def quotient_weights():
    """Exhaust two triangles to check the exact orientation-summed observable."""
    words = tuple(product((0, 1), repeat=3))
    def quotient(x):
        return tuple(v ^ x[0] for v in x)

    def walls(x):
        return sum(x[i] != x[(i+1) % 3] for i in range(3))

    count = 0
    for t in (F(1, 7), F(2, 5)):
        for crossing in ((0, 1), (0, 1, 2)):
            law = defaultdict(F)
            for a, b in product(words, repeat=2):
                j = sum(a[v] != b[v] for v in crossing)
                law[quotient(a), quotient(b)] += t**(walls(a)+walls(b)+j)
            for (a, b), actual in law.items():
                j = sum(a[v] != b[v] for v in crossing)
                assert actual == 2*t**(walls(a)+walls(b))*(t**j+t**(len(crossing)-j))
                count += 1
    return count


if __name__ == "__main__":
    scalar_bounds()
    sides = (8, 16, 32, 64, 24, 48, 96, 192)
    cycles, runs, masks, energies = map(sum, zip(*(torus_control(s) for s in sides)))
    print(f"Across {len(sides)} tori and all four gcd classes, checked {cycles:,} cyclic "
          f"orbits, {runs:,} proper intervals, {masks} cuts and {energies} regional energies.")
    print(f"Verified all scalar margins and {quotient_weights()} exact orientation sums.")
