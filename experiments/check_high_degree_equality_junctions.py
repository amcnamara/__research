"""Check signed local odds, read-degree moments, and the exact zero-cutoff example."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, prod
from random import Random

from check_heat_bath_at_biased_equality_junctions import source_profile
from check_sat_loss_at_five_row_junctions import clause_weight
from heat_bath_at_biased_equality_junctions import COLD, expanded_source


def signed_rows(n, edges, units, rng):
    original, last = expanded_source(n, edges, units)
    per_site = [0]*n
    changed = 0
    rows = []
    for i, (u, v) in enumerate(edges):
        reversed_edge = rng.randrange(3) == 0
        if reversed_edge:
            per_site[u-1] += 1
            per_site[v-1] += 1
            changed += 1
        rows.extend(tuple(-l if reversed_edge and abs(l) == v else l for l in row)
                    for row in original[4*i:4*i+4])
    for i in range(n*units):
        site = 1+i//units
        flipped = rng.randrange(3) == 0
        per_site[site-1] += int(flipped)
        changed += int(flipped)
        pos = 4*(len(edges)+i)
        rows.extend(tuple(-l if flipped and abs(l) == site else l for l in row)
                    for row in original[pos:pos+4])
    for _ in range(3):
        sites = rng.sample(range(1, n+1), 3)
        rows.append(tuple(v if rng.randrange(2) else -v for v in sites))
        for v in sites:
            per_site[v-1] += 1
        changed += 1
    return original, rows, last, per_site, changed


def local_signed_controls():
    n, units = 4, 2
    edges = list(combinations(range(1, n+1), 2))
    rng = Random(33019)
    scores = odds = 0
    for _ in range(16):
        original, rows, last, load, changed = signed_rows(n, edges, units, rng)
        gauge = rng.getrandbits(n)
        gauged = [tuple(-l if (gauge >> (abs(l)-1)) & 1 else l for l in row)
                  for row in rows]
        for x in range(1 << n):
            word = x | (rng.getrandbits(last-n) << n)
            p0, p1 = source_profile(original, word), source_profile(rows, word)
            assert p1 == source_profile(gauged, word ^ gauge)
            assert p1[0] <= p0[0]+changed
            scores += 1
            for i in range(n):
                core_zero = word & ~(1 << i)
                core_one = core_zero | (1 << i)
                old_zero, old_one = (source_profile(original, y) for y in (core_zero, core_one))
                new_zero, new_one = (source_profile(rows, y) for y in (core_zero, core_one))
                powers = [e-f-g+h for e,f,g,h in zip(new_one,new_zero,old_one,old_zero)]
                for decorated in (False, True):
                    h = TABLES[decorated]
                    ratio = prod(a**p for a,p in zip(h, powers))
                    cap = 1 << (518*load[i])
                    assert 1 <= ratio*cap and ratio <= cap
                    odds += 1
    return scores, odds


TABLES = {dec: tuple(clause_weight((1,)*k+(0,)*(3-k), COLD, dec) for k in range(4))
          for dec in (False, True)}


def read_degree_controls():
    cases = [(6, [(i, (i+1)%6) for i in range(6)]),
             (8, [(i,i^(1 << bit)) for i in range(8) for bit in range(3)
                  if i < (i^(1 << bit))]),
             (8, [(i,j) for i in range(4) for j in range(4,8)]),
             (7, list(combinations(range(7), 2)))]
    moments = 0
    for n, edges in cases:
        neighbors = [sum(1 << (u if v == i else v) for u,v in edges if i in (u,v))
                     for i in range(n)]
        d = neighbors[0].bit_count()
        for minimum in range(1, d+1):
            p = F(sum(comb(d, k) for k in range(minimum)), 1 << d)
            sizes = [sum((x&mask).bit_count() < minimum for mask in neighbors)
                     for x in range(1 << n)]
            for w in (2, 3, 7):
                actual = F(sum(w**b for b in sizes), 1 << n)
                assert actual**d <= (1+p*(w**d-1))**n
                moments += 1
    return moments


def threshold_fixture():
    d = 8320
    n, c = 2*d, 3*d//10
    s0 = 2*(d+2*c)*n
    assert 32*c*n == 3*s0
    assert 45*d*252-64*259*(d//2) >= 64*47*d
    reversed_matchings, reversed_units = 16, 8
    assert reversed_matchings+reversed_units+1 <= d//128
    assert F(256)*3/10-64-F(518,128) > 8
    rng = Random(309256)
    x = [rng.getrandbits(1) for _ in range(n)]
    counts = [sum(x[:d]), sum(x[d:])]
    # These named triples are disjoint. Each has a positive preferred literal.
    extras = [(i, i+1, i+2) for i in range(0, n-2, 3)]

    def score():
        u, v = counts
        z = n-u-v
        base = u*(d-v)+v*(d-u)+c*z
        delta = sum(1-2*(x[i] != x[d+(i+j)%d])
                    for i in range(d) for j in range(reversed_matchings))
        delta += reversed_units*(n-2*z)
        residual = sum(not (x[a] or not x[b] or x[e]) for a,b,e in extras)
        return base, base+residual, base+delta+residual

    start = score()
    if 32*min(start) <= 3*(s0+len(extras)):
        raise AssertionError("expected a genuinely failing fair starting word")
    for _ in range(2*n):
        v = rng.randrange(n)
        # The lower bound on each actual single-site probability is rigorous.
        # On this fixed record, the first 32 random digits settle every refresh.
        assert 8*counts[1-v//d] >= 3*d
        assert rng.getrandbits(32) < (1 << 32)-1
        if not x[v]:
            counts[v//d] += 1
            x[v] = 1
    final = score()
    assert 16*final[0] < s0
    assert 16*max(final[1:]) < s0+len(extras)
    return s0, len(extras), start, final, n-sum(counts)


if __name__ == "__main__":
    for h in TABLES.values():
        assert max(h) < (1 << 257)*min(h)
    print("signed scores and literal odds", *local_signed_controls())
    print("exact read-degree exponential moments", read_degree_controls())
    print("degree 8320: clauses, extra rows, three initial/final losses, final zeros",
          threshold_fixture())
