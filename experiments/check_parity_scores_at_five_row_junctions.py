"""Literal, coset, and full-partition controls for the five-row parity estimator."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import literal_controls, print_native
from parity_scores_at_five_row_junctions import (
    COLD, SourcePackets, normalized_interval, positive_log2_bounds,
    shared_spin_interval, signed_score_interval, thermal_table, two_probe_consistency,
    with_native_scale,
)
from signed_pair_summaries_on_affine_sat import clauses_for
from uniform_xor_packet_failures import finite_scopes, image_words, literal_failures


def constants():
    assert 160**160 < 2**140 * 47**47 * 113**113  # H2(47/160) < 7/8.
    assert F(47, 160)*F(255, 256) > F(7, 24)
    assert 252*F(47, 160)-F(1, 8) > 18*(4+F(1, 10))
    assert F(253, 2)-252*F(47, 160)+35 < 90-F(1, 1000)
    for n in (0, F(1, 8)):
        for e in (0, F(1, 256)):
            yes = normalized_interval(n, 1, e, True)
            no = normalized_interval(n, 1, e, False)
            s = 4-3*e
            assert yes[0]-no[1] > 18*s
            for lo, hi in (yes, no):
                assert hi-lo+F(1, 1000) < 18*s
    checks = 0
    for decorated in (False, True):
        floor = 36 if decorated else 18
        hs = thermal_table(decorated)
        good, bad = hs[1]**3*hs[3], hs[0]*hs[2]**3
        assert 8*COLD < bad/good < 16*COLD
        assert all(floor <= h/COLD**(k == 0) < 8*floor for k, h in enumerate(hs))
        assert all(hi-lo < F(1, 10000) for lo, hi in
                   (positive_log2_bounds(good), positive_log2_bounds(floor)))
        for t in (COLD, F(1, 2)):
            table = thermal_table(decorated, t)
            for bit in (0, 1):
                clauses = clauses_for([(1, 2, 3)], bit)
                factors = []
                for bits in product(range(2), repeat=3):
                    value = prod(table[sum(bits[abs(v)-1] ^ (v < 0) for v in row)]
                                 for row in clauses)
                    even = sum(bits) % 2 == bit
                    assert value == (table[1]**3*table[3] if even else table[0]*table[2]**3)
                    factors.append((bits, value))
                    checks += 1
                for size in (0, 1, 2):
                    for positions in combinations(range(3), size):
                        for pins in product(range(2), repeat=size):
                            counts = Counter(w for x, w in factors if tuple(x[i] for i in positions) == pins)
                            assert len(counts) == 2 and set(counts.values()) == {1 << (2-size)}
                            checks += 1
    return checks


def weighted_interval(hist, intact, table, floor):
    """Outward dyadic bounds on sum theta**fail times the optional ordinary factor H/L."""
    precision = 24
    scale = 1 << precision
    u = table[0]*table[2]**3/(table[1]**3*table[3]*COLD)
    def dyad(z):
        scaled = z*scale
        return scaled.__floor__(), scaled.__ceil__()
    odds = dyad(u)
    lower = upper = 0
    denominator = (256+precision)*(intact+1)
    for (failed, truths), multiplicity in hist.items():
        zero = int(truths == 0)
        factor = F(1) if truths is None else table[truths]/(floor*COLD**zero)
        vlo, vhi = dyad(factor)
        shift = denominator-(256+precision)*failed-256*zero-precision
        lower += (multiplicity * odds[0]**failed * vlo) << shift
        upper += (multiplicity * odds[1]**failed * vhi) << shift
    return F(lower, 1 << denominator), F(upper, 1 << denominator)


def integer_log2(value):
    exp = value.numerator.bit_length()-value.denominator.bit_length()
    return exp - (value < F(2)**exp)


def prepare_fixture():
    scopes = finite_scopes()
    words = image_words(scopes, 15)
    yes = next(x for x in words if x.bit_count() == 60)
    no = 0x5c14312c5cabfc07eb76709163cc97
    replaced = next(i for i in range(120) if ((yes ^ no) >> i & 1) == 0)
    sources = [clauses_for(scopes, sign) for sign in (yes, no)]
    ordinary = sources[0][4*replaced]
    assert ordinary == sources[1][4*replaced] and yes.bit_count() == no.bit_count()
    hists = []
    for signing in (yes, no):
        pure, mixed = Counter(), Counter()
        for x, image in enumerate(words):
            fail = signing ^ image
            pure[fail.bit_count(), None] += 1
            truth = sum((x >> (abs(v)-1) & 1) ^ (v < 0) for v in ordinary)
            mixed[fail.bit_count()-(fail >> replaced & 1), truth] += 1
        hists.append((pure, mixed))
    assert [min(j for j, _ in a) for a, _ in hists] == [0, 40]
    return scopes, (yes, no), sources, replaced, hists


def conditional_moments(scopes, signs):
    count = 0
    for sign in signs:
        values = literal_failures(scopes, sign, 15)
        # Bit 0 is the common source between the intact and ordinary pieces.
        odd = ((1 << (1 << 15))-1)//3*2
        for i, a in enumerate(values):
            first = a & odd
            assert first.bit_count() == 1 << 13
            count += 1
            for j, b in enumerate(values[:i]):
                second = first & b
                assert second.bit_count() == 1 << 12
                count += 1
                for c in values[:j]:
                    assert (second & c).bit_count() == 1 << 11
                    count += 1
    return count


def glued_groups(rows, replaced):
    """Three 120-scope copies sharing junction 1, with a single in-core replacement."""
    groups = []
    for block in range(3):
        for i, row in enumerate(rows):
            if block == 2 and i//4 == replaced and i % 4 != 0:
                continue
            groups.append(tuple(v if abs(v) == 1 else
                                (1 if v > 0 else -1)*(abs(v)+14*block) for v in row))
    return groups


def realize_source_word(rows, source, decorated):
    anchor, last, blocks = print_native(rows, decorated)
    bits = {i: (source >> (i-1)) & 1 for i in range(1, anchor)}
    bits[anchor] = 0
    cursor = anchor
    for row in rows:
        v = bits[anchor]
        first_true = next((i for i, lit in enumerate(row) if bits[abs(lit)] == (lit > 0)), None)
        for i in range(3):
            nxt = v ^ (i == first_true)
            bits[cursor+1], bits[cursor+2], bits[cursor+3] = nxt, 1, 1
            cursor += 3
            if decorated:
                cursor += 1
                bits[cursor] = 1-v
            v = nxt
        cursor += 1
        bits[cursor] = cursor % 2
    assert len(bits) == cursor == last
    count = sum(map(len, blocks))
    assert count == (25 if decorated else 19)*len(rows)
    assert sum(direct_loss(block, bits) for block in blocks) == direct_loss(rows, bits)
    return count


def fixture_scores(sources, replaced, hists, rng):
    results, lifts = [], 0
    for decorated in (False, True):
        floor = 36 if decorated else 18
        table = thermal_table(decorated)
        normalized = []
        for idx, (rows, (pure, mixed)) in enumerate(zip(sources, hists)):
            full = weighted_interval(pure, 120, table, floor)
            single = weighted_interval(mixed, 119, table, floor)
            # At either value of the common spin, each intact copy contributes full/2.
            glued = (full[0]**2*single[0]/4, full[1]**2*single[1]/4)
            normalized.append((full, glued))
            for groups, interval, r, e in ((rows, full, 120, 0),
                                           (glued_groups(rows, replaced), glued, 360, 1)):
                shuffled = [tuple(rng.sample(row, 3)) for row in groups]
                rng.shuffle(shuffled)
                source = SourcePackets.recognize(shuffled)
                assert source.satisfies_parity_rows() == (idx == 0)
                assert len(source.ordinary) == e and len(source.equations) == r-e
                n, s = len(source.names), len(groups)
                norm = normalized_interval(n, r, e, idx == 0)
                assert integer_log2(interval[0]) >= norm[0] and integer_log2(interval[1])+1 <= norm[1]
                lower, upper = signed_score_interval(source, decorated)
                assert upper-lower < 18*s
                actual = with_native_scale(integer_log2(interval[0]), integer_log2(interval[1])+1,
                                           r-e, e, decorated)
                midpoint = (lower+upper)/2
                assert max(midpoint-actual[0], actual[1]-midpoint) < 9*s
                certificate = source.syndrome_checks()
                charges = sum(b << i for i, (_, b) in enumerate(source.equations))
                assert any((h & charges).bit_count() % 2 for h in certificate) == (idx == 1)
                for _ in range(4):
                    x = rng.getrandbits(n)
                    failures = sum((((m & x).bit_count() % 2) ^ b) << i
                                   for i, (m, b) in enumerate(source.equations))
                    assert all(((failures ^ charges) & h).bit_count() % 2 == 0 for h in certificate)
                    lifts += realize_source_word(groups, x, decorated)
        for test, r, e in ((0, 120, 0), (1, 360, 1)):
            yes, no = (pair[test] for pair in normalized)
            lo, hi = integer_log2(yes[0]/no[1]), integer_log2(yes[1]/no[0])
            assert lo == hi and lo > 18*(4*r-3*e)
            results.append((decorated, r, e, lo))
    return results, lifts


def ordinary_histogram(rows, n):
    masks = [(sum(1 << (abs(v)-1) for v in row),
              sum(1 << (-v-1) for v in row if v < 0)) for row in rows]
    hist = Counter()
    for x in range(1 << n):
        counts = [0, 0, 0, 0]
        for mask, corner in masks:
            counts[((x ^ corner) & mask).bit_count()] += 1
        hist[tuple(counts)] += 1
    return hist


def ordinary_interval(hist, table, floor, e):
    numerators = [v/(floor*COLD**(i == 0))*(1 << 24) for i, v in enumerate(table)]
    bounds = []
    for rounding in (F.__floor__, F.__ceil__):
        powers = [[rounding(v)**j for j in range(e+1)] for v in numerators]
        total = sum((mult*prod(p[c] for p, c in zip(powers, counts))) << (256*(e-counts[0]))
                    for counts, mult in hist.items())
        bounds.append(F(total, 1 << (280*e)))
    return bounds


def extensive_ordinary(scopes, signs, sources, hists):
    images = image_words(scopes, 15)
    for sign in signs:
        # The two shared coordinates come from different classes. Every coset
        # word has precisely one preimage at each of their four assignments.
        counts = Counter((v ^ sign, (x & 1) | ((x >> 4) & 2)) for x, v in enumerate(images))
        assert len(counts) == len(set(images))*4 and set(counts.values()) == {1}
    measurements = []
    for e in (12, 120):
        residual = []
        for i in range(e):
            scope = scopes[(13*i) % len(scopes)]
            corner = (5*i+2) % 8
            residual.append(tuple(-v if corner >> j & 1 else v for j, v in enumerate(scope)))
        hist = ordinary_histogram(residual, 15)
        def joined(shared):
            return [tuple(v if abs(v) in shared else
                          (1 if v > 0 else -1)*(abs(v)+15) for v in row) for row in residual]
        for di, rows in enumerate(sources):
            for decorated in (False, True):
                table, floor = thermal_table(decorated), 36 if decorated else 18
                part_a = weighted_interval(hists[di][0], 120, table, floor)
                part_b = ordinary_interval(hist, table, floor, e)
                original = rows+joined({1, 6})
                actual_shared = len({1, 6} & {abs(v) for row in residual for v in row})
                assert actual_shared == 2
                actual = [integer_log2(a*b/(1 << actual_shared)) for a, b in zip(part_a, part_b)]
                full = with_native_scale(actual[0], actual[1]+1, 120, e, decorated)
                approx = shared_spin_interval(SourcePackets.recognize(original), decorated)
                middle = sum(approx)/2
                assert max(middle-full[0], full[1]-middle) < 9*len(original)
                measurements.append((e, di, decorated, actual[0]))
        if e == 120:
            try:
                shared_spin_interval(SourcePackets.recognize(sources[0]+joined({1, 2})), False)
            except ValueError as exc:
                assert 'does not project' in str(exc)
            else:
                raise AssertionError("two spins in the same class are dependent in this kernel")
    return measurements


def all_probe_answers():
    # All charges and all uniform dual checks on an eight-row support.
    scopes = [(1, b, c) for b in (2, 3) for c in (4, 5, 6, 7)]
    basis = SourcePackets.recognize(clauses_for(scopes, 0)).syndrome_checks()
    checks = [0]
    for h in basis:
        checks.extend(v ^ h for v in checks[:])
    rng = Random(50)
    comparisons = 0
    for y in range(1 << len(scopes)):
        data = SourcePackets.recognize(clauses_for(scopes, y))
        charges = sum(b << i for i, (_, b) in enumerate(data.equations))
        query = lambda h: (h & charges).bit_count() % 2
        zero = sum(query(h) == 0 for h in checks)
        consistent = data.satisfies_parity_rows()
        assert zero == (len(checks) if consistent else len(checks)//2)
        assert (zero*zero == len(checks)**2) == consistent
        if consistent:
            assert two_probe_consistency(basis, query, rng)
        comparisons += len(checks)
    return comparisons


if __name__ == '__main__':
    scopes, signs, sources, replaced, hists = prepare_fixture()
    print('Local packet and marginal checks:', constants(), flush=True)
    print('Literal named assignments:', sum(literal_controls(d) for d in (False, True)), flush=True)
    print('Conditional packet intersections:', conditional_moments(scopes, signs), flush=True)
    print('Global parity checks:', all_probe_answers(), flush=True)
    results, lifts = fixture_scores(sources, replaced, hists, Random(926))
    print('Certified native log-gap floors (decorated, original packets, replacements, bits):', results)
    print('Printed clauses verified on complete lifts:', lifts)
    print('Ordinary-part normalized log floors:', extensive_ordinary(scopes, signs, sources, hists))
