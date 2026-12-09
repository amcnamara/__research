"""Price both parity sectors and check the actual named SAT words from identical signed files."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

from check_colliding_pivot_seeds_and_signed_native_rows import score_original
from check_entangled_pivot_sources_on_registered_sat_words import ghz_four_word
from check_fair_radius_one_rules_on_registered_sat_stars import scaled_socket
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_sharp_curvature_of_optimized_sat_banks import negative_radius
from check_sources_shared_by_all_sites_of_a_signed_sat_pivot import disjoint_owners, star_incidence
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from packed_numbered_words_on_physical_sat_conflicts import PackedNative


def count_distribution(n):
    return [F(comb(n, i)*3**(n-i), 4**n) for i in range(n+1)]


def region_prices():
    hist = count_distribution(15)
    mean = sum(min(i, j)*a*b for i, a in enumerate(hist) for j, b in enumerate(hist))
    other = count_distribution(14)
    prices = []
    atoms = list(product((0, 1), repeat=4))
    for sector in (0, 1):
        active = [w for w in atoms if sum(w) % 2 == sector]
        for k in range(4):
            for sites in combinations(range(4), k):
                restricted = Counter(tuple(w[i] for i in sites) for w in active)
                assert len(restricted) == 2**k and set(restricted.values()) == {2**(3-k)}
        counts = Counter((w[0]*w[1], w[2]*w[3]) for w in active)
        selected = sum(F(n, 8)*min(i+s, j+t)*a*b
                       for (s,t), n in counts.items()
                       for i,a in enumerate(other) for j,b in enumerate(other))
        prices.append((mean+selected)/2)
    target = F(45, 16)
    assert prices[1] < target < prices[0]
    assert prices[0]-prices[1] == F(1564232384641751, 144115188075855872)
    lo, hi = negative_radius(15)
    registered = (mean-F(15, 2*DEGREE)*hi, mean-F(15, 2*DEGREE)*lo)
    assert F(281705929268,10**11) < registered[0] < registered[1] < F(281705929269,10**11)
    assert mean-F(15, 2*47132)*hi > target > mean-F(15, 2*47131)*lo
    print('Degree-two parity prices and registered pure curvature floor',
          list(map(float, prices)), tuple(map(float, registered)), flush=True)


def returned_groups(stars, selected):
    groups = {}
    for p in selected:
        plus = next(row for row in stars[p] if row[0] > 0)
        minus = next(row for row in stars[p] if row[0] < 0)
        groups[p] = (*plus[1:], *minus[1:])
    covered = [abs(x) for group in groups.values() for x in group]
    assert len(covered) == len(set(covered)) == 240
    for p, rows in stars.items():
        here = {abs(x) for _, a, b in rows for x in (a, b)}
        assert len(here) == 60
        touched = [sum(abs(x) in here for x in group) for owner, group in groups.items() if owner != p]
        assert max(touched) <= 1
    return groups


def raw_comparison():
    source = scaled_socket()
    totals = 0
    with TemporaryDirectory() as folder:
        for decorated in (False, True):
            path = Path(folder)/f'socket-{int(decorated)}.i32'
            digest = write_native(path, source, decorated)
            wire = PackedNative(path)
            vertices = {abs(x) for row in iter_unpack('<iii', path.read_bytes()) for x in row}
            stars, sites = star_incidence(wire.raw.rows)
            selected = sorted({p for p, _ in disjoint_owners(stars).values()})
            assert len(selected) == 60 and len(stars) == 120 and len(sites) == 3600
            groups = returned_groups(stars, selected)
            words = [ghz_four_word(stars, sites, selected, sector, Random(167)) for sector in (0,1)]
            changed = {v for v in sites if words[0][v] != words[1][v]}
            assert changed == {abs(group[-1]) for group in groups.values()}
            for sector, word in enumerate(words):
                assert all(sum(word[abs(x)] ^ (x < 0) for x in group) % 2 == sector
                           for group in groups.values())
            scores = [score_original(path, wire, vertices, word) for word in words]
            assert scores == [(340,338), (333,326)]
            assert min(scores[0]) > F(45*len(stars),16) > max(scores[1])
            totals += 4*len(wire.rows)
            print('Original input, digest, two orientations in each sector, numbered rows',
                  'decorated' if decorated else 'bare', digest, scores, len(wire.rows), flush=True)
    assert totals == 633600
    print('Complete words and independently evaluated original clauses', 8, totals)


if __name__ == '__main__':
    region_prices()
    raw_comparison()
