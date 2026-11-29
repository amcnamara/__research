"""Count terminal frequency supports and test an all-cubic proper source attaining both bounds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

from affine_orbit_tests_for_native_pair_merges import echelon
from check_logarithmic_width_four_bin_reprints import loss_directions, parity_rows, profile
from merging_coordinates_of_the_loss_frequency_span import MergedProfilePrint, mergeable_pair, puncturable_site
from winding_at_signed_five_row_junctions import thermal_table


def direction(sites):
    return sum(1 << j for j in sites)


def terminal_counts(directions, width):
    rank = len(echelon(directions))
    v = (1 << (width-rank))-1
    counts = Counter(h.bit_count() for h in directions)
    assert mergeable_pair(directions, width) is None
    assert 3*counts[3] >= comb(v, 2)
    if puncturable_site(directions, width) is None:
        assert counts[2] >= v
        assert 3*counts[3] >= 4*comb(v, 2)
        return True
    return False


def exhaustive_small():
    tested = old_terminal = decorated_terminal = 0
    for width in range(1, 5):
        masks = [h for h in range(1, 1 << width) if h.bit_count() <= 3]
        for present in range(1 << len(masks)):
            directions = [h for i, h in enumerate(masks) if (present >> i) & 1]
            union = 0
            for h in directions:
                union |= h
            if union != (1 << width)-1:
                continue
            tested += 1
            if mergeable_pair(directions, width) is None:
                old_terminal += 1
                decorated_terminal += terminal_counts(directions, width)
    return tested, old_terminal, decorated_terminal


def doubled(s):
    v = (1 << s)-1
    pairs = {3 << (2*i) for i in range(v)}
    cubics = set()
    for x, y in combinations(range(1, v+1), 2):
        z = x ^ y
        if z <= y:
            continue
        for a, b in product(range(2), repeat=2):
            cubics.add(direction((2*(x-1)+a, 2*(y-1)+b, 2*(z-1)+(a ^ b))))
    return pairs, cubics


def replacement_test(s, pairs, cubics):
    """Substitute one site by any parity of the remaining ones. Allow both 2↔3 degree changes."""
    v = (1 << s)-1
    width = 2*v
    directions = pairs | cubics
    checked = valid = 0
    for site in range(width):
        unit = 1 << site
        mate = 1 << (site ^ 1)
        incident = [h ^ unit for h in cubics if h & unit]
        assert len(incident) == v-1 and all(h.bit_count() == 2 for h in incident)
        assert sum(incident) == (1 << width)-1-unit-mate
        assert all((a & b) == 0 for a, b in combinations(incident, 2))
        if s >= 3:
            # A singleton parity must avoid every incident exterior pair and
            # then collapses the mate pair. Parities of size 2,3,4 must meet
            # every disjoint exterior pair, of which there are v-1 > 4.
            assert v-1 > 4
        if s > 3:
            continue
        for mask in range(1 << width):
            if mask & unit:
                continue
            checked += 1
            # A rank-preserving projection has kernel generator unit ^ mask
            # outside the old span, i.e. nonzero sum of its address labels.
            syndrome = site//2+1
            for j in range(width):
                if mask & (1 << j):
                    syndrome ^= j//2+1
            transformed = [((h ^ unit) ^ mask) if (h & unit) else h for h in directions]
            if all(z.bit_count() in (2, 3) for z in transformed):
                assert (len(echelon(transformed)) == width-s) == bool(syndrome)
                valid += int(bool(syndrome))
    if s <= 3:
        assert (valid > 0) == (s == 2)
    return checked, valid


def projective_control(s):
    v = (1 << s)-1
    pairs, cubics = doubled(s)
    terminal = pairs | cubics
    assert len(pairs) == v and len(cubics) == 4*comb(v, 2)//3
    assert len(echelon(terminal)) == 2*v-s and terminal_counts(terminal, 2*v)
    # The extra bit is linear on every supported direction, including its
    # sums: it is the parity of all second-copy coordinates before the lift.
    second_copies = sum(1 << (2*i+1) for i in range(v))
    preimage = {(h << 1) | ((h & second_copies).bit_count() % 2) for h in terminal}
    assert all(h.bit_count() == 3 for h in preimage)
    assert len(echelon(preimage)) == len(echelon(terminal))
    assert puncturable_site(preimage, 2*v+1) == 0
    assert {h >> 1 for h in preimage} == terminal
    return preimage, replacement_test(s, pairs, cubics)


def literal_preimage(s, preimage):
    n = 2*((1 << s)-1)+1
    rows = [row for h in sorted(preimage)
            for row in parity_rows(tuple(j+1 for j in range(n) if h & (1 << j)))]
    compact = MergedProfilePrint(rows, decorated_weights_only=True)
    assert compact.punctures == (1,) and compact.base_width == n-1
    assert set(compact.spectrum)-{0} == preimage and len(compact.rows) == len(rows)
    table = thermal_table(True, Fraction(1, 2))
    rng = Random(178+s)
    words = range(1 << n) if s == 2 else [0, (1 << n)-1, *(rng.getrandbits(n) for _ in range(62))]
    hist = []
    for word in words:
        y, free = compact.compress(word)
        assert compact.lift(y, free) == word
        old, new = profile(rows, word), profile(compact.rows, y)
        hist.append(old)
        assert old == compact.truth_counts(y) and old[0] == new[0]
        assert prod(h**v for h, v in zip(table, old)) == prod(h**v for h, v in zip(table, new))
    if s == 2:
        assert loss_directions(hist) == preimage
    return len(rows), len(words)


if __name__ == "__main__":
    print("small live supports, merge terminals, puncture-and-merge terminals", exhaustive_small(), flush=True)
    for dimension in range(2, 6):
        source, replacements = projective_control(dimension)
        print("dimension, cubic support, replacement masks and legal replacements",
              dimension, len(source), *replacements, flush=True)
        if dimension <= 3:
            print("proper original clauses, restored named assignments", *literal_preimage(dimension, source))
