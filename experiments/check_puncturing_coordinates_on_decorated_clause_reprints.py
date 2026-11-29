"""Puncture/merge eligibility, named inverses, and actual decorated block weights."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

from check_logarithmic_width_four_bin_reprints import (
    absolute_partition, checked_conditional, corner, linear_span, loss_directions,
    parity_rows, permitted_pairs, profile,
)
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from merging_coordinates_of_the_loss_frequency_span import MergedProfilePrint, puncturable_site
from reprinting_ordinary_loss_at_binary_rank import OrdinaryRankPrint
from transporting_private_words_between_clause_profiles import PrivateWordTransport
from winding_at_signed_five_row_junctions import COLD


def active_projection(mask, blocks):
    return sum(((mask & block).bit_count() % 2) << j for j,block in enumerate(blocks))


def possible_punctures(directions, width):
    span = linear_span(directions)
    return {j for j in range(width) if 1 << j not in span
            and all(h.bit_count() == 3 or not (h >> j & 1) for h in directions)}


def quadratic_pair(a, b, padding, charge=1):
    return [corner((a,b,padding), c) for c in range(8) if (c & 3).bit_count() % 2 == charge]


def disjoint_triples(count):
    return [row for j in range(count) for row in parity_rows((3*j+1,3*j+2,3*j+3))]


def small_cases():
    rng = Random(231771)
    cases = [((),5), (disjoint_triples(1),6), (disjoint_triples(2),8),
             (disjoint_triples(3),9),
             (parity_rows((1,2,3)) + quadratic_pair(1,4,5),6),
             ([corner((2,4,5), c) for c in range(8)],7)]
    for n in range(3,9):
        for run in range(10):
            rows = []
            for _ in range(rng.randint(1,n+2)):
                scope = rng.sample(range(1,n+1), 3)
                order = rng.randint(1,3)
                parity = rng.randrange(2)
                if run % 4 == 0:
                    rows.append(corner(scope, rng.randrange(8)))
                else:
                    mask = (1 << order)-1
                    rows.extend(corner(scope,c) for c in range(8)
                                if (c & mask).bit_count() % 2 == parity)
            rng.shuffle(rows)
            cases.append((rows,n))

    totals = Counter()
    for rows,n in cases:
        values = [profile(rows,w) for w in range(1 << n)]
        directions = loss_directions(values)
        rank = len(linear_span(directions)).bit_length()-1
        ordinary = MergedProfilePrint(rows,names=n)
        reduced = MergedProfilePrint(rows,names=n,decorated_weights_only=True)
        assert reduced.rank == rank == ordinary.rank and not ordinary.punctures
        assert len(reduced.rows) == len(rows)
        assert all(len(row) == len(set(map(abs,row))) == 3 and
                   all(1 <= abs(v) <= reduced.width for v in row) for row in reduced.rows)
        # Independently replay puncture-first, then lexicographic merging, using
        # an exhaustive binary span for every intermediate coordinate system.
        active = [1 << j for j in range(n) if any(h >> j & 1 for h in directions)]
        removed = []
        while True:
            current = {active_projection(h,active) for h in directions}
            candidates = possible_punctures(current,len(active))
            expected = min(candidates,default=None)
            assert puncturable_site(current,len(active)) == expected
            pairs = permitted_pairs(current,len(active))
            totals["states"] += 1
            if expected is not None:
                removed.append(active.pop(expected))
            elif pairs:
                i,j = min(pairs)
                active[i] |= active.pop(j)
            else:
                break
        assert tuple(active) == reduced.clusters and tuple(removed) == reduced.punctures
        assert len(active) >= 2*((1 << (len(active)-rank))-1)
        assert reduced.width == (max(3,len(active)) if rows else 0)
        totals["punctures"] += len(removed)
        totals["merges"] += sum(b.bit_count()-1 for b in (*active,*removed))
        used = set()
        for x,old in enumerate(values):
            y,free = reduced.compress(x)
            assert reduced.lift(y,free) == x and reduced.truth_counts(y) == old
            assert 0 <= y < 1 << reduced.width and 0 <= free < 1 << len(reduced.free)
            used.add((y,free))
            new = profile(reduced.rows,y)
            shift = new[3]-old[3]
            assert tuple(b-a for a,b in zip(old,new)) == (0,shift,-2*shift,shift)
            totals["different"] += old != new
            totals["atoms"] += 1
        assert len(used) == 1 << (reduced.width+len(reduced.free))
    assert min(totals.values()) > 0
    return dict(totals)


def lines(d):
    return [(a,b,a^b) for a,b in combinations(range(1,1 << d),2) if a^b > b]


def projective_and_doubled_points():
    results = []
    for d in range(2,6):
        n = (1 << d)-1
        rows = [r for triple in lines(d) for r in parity_rows(triple)]
        standard = MergedProfilePrint(rows)
        reduced = MergedProfilePrint(rows,decorated_weights_only=True)
        assert standard.base_width == n and len(reduced.punctures) == 1
        assert reduced.base_width == n-1 and reduced.width == max(3,n-1)
        assert n-1 == 2*((1 << (reduced.base_width-reduced.rank))-1)
        results.append((d,n,reduced.width))
    for d in (2,3):
        # Each projective point has two coordinates with their own live
        # quadratic pair. Every pair on different points lies in a cubic.
        n = 2*((1 << d)-1)
        rows = []
        for i in range(0,n,2):
            rows.extend(quadratic_pair(i+1,i+2,1+(i+2)%n))
        for a,b,c in lines(d):
            for t in (0,1):
                for u in (0,1):
                    rows.extend(parity_rows((2*a-1+t, 2*b-1+u, 2*c-1+(t^u))))
        reduced = MergedProfilePrint(rows,decorated_weights_only=True)
        assert reduced.rank == n-d and reduced.base_width == n
        assert not reduced.punctures and all(v.bit_count() == 1 for v in reduced.clusters)
    return results


def polynomial_product(left, right):
    result = Counter()
    for a,n in left.items():
        for b,m in right.items():
            result[a+b] += n*m
    return result


def fixed_anchor_blocks(decorated):
    row = (1,-2,3)
    anchor, last, blocks = print_native([row],decorated)
    masks = literal_masks(blocks[0])
    spectra = {}
    total = 0
    for bits in range(8):
        k = sum(((bits >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)
        for root in (0,1):
            raw = bits | (root << (anchor-1))
            hist = Counter(loss(masks,raw | (w << anchor)) for w in range(1 << (last-anchor)))
            assert hist == spectra.setdefault(k,hist)
            total += sum(hist.values())
    assert (polynomial_product(spectra[2],spectra[2]) ==
            polynomial_product(spectra[1],spectra[3])) == decorated
    return spectra,total


def physical_checks():
    histograms = [fixed_anchor_blocks(dec) for dec in (False,True)]
    rng = Random(321809)
    full_draws = changed_bare = 0
    for cells in (1,3):
        rows = disjoint_triples(cells)
        reduced = MergedProfilePrint(rows,names=3*cells+2,decorated_weights_only=True)
        compact = OrdinaryRankPrint(reduced.rows,names=reduced.width)
        assert len(reduced.punctures) == cells
        assert cells != 1 or reduced.base_width == 2 and reduced.width == 3
        for dec in (False,True):
            hist, _ = histograms[dec]
            for t in (Fraction(1,2),COLD):
                # G contains the actual free closing pad. The junction table H
                # used by the absolute-partition calculation is G/2.
                local = [sum(m*t**j for j,m in hist[k].items())/2 for k in range(4)]
                source_z = absolute_partition(rows,reduced.names,local)
                small_z = absolute_partition(reduced.rows,reduced.width,local)
                ratios = set()
                for y in range(1 << reduced.width):
                    old = profile(rows,reduced.lift(y))
                    new = profile(reduced.rows,y)
                    ratios.add(prod(w**(a-b) for w,a,b in zip(local,old,new)))
                assert (ratios == {1}) == dec
                if not dec:
                    assert len(ratios) > 1 and source_z != small_z*(1 << len(reduced.free))
                    changed_bare += 1
                else:
                    assert source_z == small_z*(1 << len(reduced.free))
                    z,small = compact.exact_native(t,dec,rng)
                    assert z == small_z
                    checked_conditional(reduced.rows,reduced.width,small,dec,t)
                    y = sum(small[v] << (v-1) for v in range(1,reduced.width+1))
                    full = reduced.complete_native(y,t,dec,rng)
                    x = sum(full[v] << (v-1) for v in range(1,reduced.names+1))
                    assert reduced.compress(x)[0] == y
                    checked_conditional(rows,reduced.names,full,dec,t)
                    full_draws += 1
                # Both modes may recover the original weights from the tagged counts.
                z,full = reduced.exact_native(t,dec,rng)
                assert z == source_z
                checked_conditional(rows,reduced.names,full,dec,t)
                full_draws += 1
    return sum(n for _,n in histograms), full_draws, changed_bare


def literal_full_score(rows, declared, dec):
    anchor, _, blocks = print_native(rows,dec)
    masks = literal_masks([row for block in blocks for row in block])
    used = anchor-1

    def score(word):
        # Move the anchor and physical bits past unused trailing junction names.
        packed = (word & ((1 << used)-1)) | ((word >> declared) << used)
        return loss(masks,packed)
    return score


def full_energy_bijections():
    rng = Random(562179)
    raw_atoms = compact_atoms = 0
    changed_signs = set()
    for rows,n in ((disjoint_triples(1),5), (disjoint_triples(3),11),
                   ([row for triple in lines(3) for row in parity_rows(triple)],8)):
        for dec in (False,True):
            reduced = MergedProfilePrint(rows,names=n,decorated_weights_only=dec)
            transport = PrivateWordTransport(reduced,dec)
            original_score = literal_full_score(rows,n,dec)
            compact_score = literal_full_score(reduced.rows,reduced.width,dec)
            private_length = (13 if dec else 10)*len(rows)
            assert transport.original_width == n+1+private_length
            assert transport.compact_width == reduced.width+1+private_length
            words = range(1 << n) if n <= 8 else [0,(1 << n)-1,*(rng.getrandbits(n) for _ in range(44))]
            for x in words:
                y,free = reduced.compress(x)
                delta = profile(rows,x)[3]-profile(reduced.rows,y)[3]
                if delta:
                    changed_signs.add((delta > 0)-(delta < 0))
                for anchor in (0,1):
                    private = rng.getrandbits(private_length)
                    word = x | (anchor << n) | (private << (n+1))
                    short,index = transport.compress(word)
                    assert index == free and short % (1 << reduced.width) == y
                    assert (short >> reduced.width) & 1 == anchor
                    assert compact_score(short) == original_score(word)
                    assert transport.lift(short,index) == word
                    raw_atoms += 1
            for i in range(40):
                short = (0 if i == 0 else (1 << transport.compact_width)-1 if i == 1
                         else rng.getrandbits(transport.compact_width))
                index = rng.getrandbits(len(reduced.free))
                word = transport.lift(short,index)
                assert transport.compress(word) == (short,index)
                assert original_score(word) == compact_score(short)
                compact_atoms += 1
            if dec:
                try:
                    PrivateWordTransport(reduced,False)
                except ValueError:
                    pass
                else:
                    raise AssertionError("bare two-block trade accepted on a punctured source")
    assert changed_signs == {-1,1}
    return raw_atoms, compact_atoms


if __name__ == "__main__":
    print("small signed prints and independent legal moves", small_cases(), flush=True)
    print("projective-line old and punctured widths", projective_and_doubled_points(), flush=True)
    print("literal private words, native transfers/draws, bare separations",
          physical_checks(), flush=True)
    print("energy-preserving full original and full compact round trips",
          full_energy_bijections(), flush=True)
