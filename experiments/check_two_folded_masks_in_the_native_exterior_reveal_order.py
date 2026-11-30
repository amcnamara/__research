"""Check the two folded masks, branch gaps and both complete native SAT returns."""

from fractions import Fraction
from itertools import product

from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_paired_native_means_on_numbered_sat_exteriors import verify_words
from fixing_numbered_sat_exteriors_by_the_paired_native_mean import (
    SCALE, bank_tails, numbered_exterior_roundings,
)
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from paired_exterior_reveals_on_two_genuine_folded_masks import balanced_frames, ordered_packet
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def supported_rows(frames):
    # The old formula has five copies of a positive three-variable clause.
    # Use one such clause in each of two distinct tags; all ones satisfies the source.
    points = tuple(product(range(1,8),repeat=2))
    left = tuple(1-(frozen&1) for moving,frozen in points)
    mask = tuple(left)
    assert len(left) == 49 and left[-1] == 0 and 0 < sum(mask) < len(mask)
    count = 0
    for i,frame in enumerate(frames):
        assert len(set(map(abs,frame))) == len(frame) == 60
        if i%2:
            assert frame == tuple(-v for v in frames[i-1])
        for j,(a,b) in enumerate(zip(frame[::2],frame[1::2])):
            assert abs(a) in (2*j+1,2*j+2) and abs(b) == 61+j
            # Undo the planted physical gauge of the chosen indexed first mask.
            phase = abs(a)-(2*j+1)
            sa,sb = (a<0)^phase, b<0
            for f,F in zip(left,mask):
                if f == (j>=15):
                    assert sa ^ F ^ sb == 1
                    count += 1
    return count


def complete_stripe():
    # In each slot, the choice of index and simultaneous reversal form four equiprobable atoms.
    for bank,second in product((0,1),repeat=2):
        values = []
        for phase,sign in product((0,1),repeat=2):
            values.append((phase^sign, second^sign^(bank==0)))
        assert sorted(values) == list(product((0,1),repeat=2))
    tails = bank_tails(0,0,15)
    mu = Fraction(sum(c*c for c in tails),SCALE)
    assert mu == Fraction(405989817103029675,144115188075855872)
    assert mu > Fraction(45,16)
    return mu


def materialized(k, expected):
    frames,gaps = balanced_frames(k)
    tests = supported_rows(frames)
    rows = ordered_packet(frames)
    reports = []
    for decorated in (False,True):
        printed = printed_rows(rows,decorated)
        for alternate in (False,True):
            details = []
            for result in numbered_exterior_roundings(printed,nonleaves_first=alternate):
                fit = result.rounding
                assert result.costs == ((0,0) if alternate else (expected,expected))
                assert fit.remainder_bound == (0 if alternate else 15*len(frames))
                if not alternate:
                    assert not any(fit.word.values()) and fit.gain == Fraction(sum(gaps),SCALE)
                verify_words(printed,result.words,result.costs)
                details.append((result.length,result.costs,fit.ties))
            assert {d[0] for d in details} == {None,1}
            reports.append((len(printed),alternate,details))
        # These are the true old-label evaluations, transported through the hidden copy gauges.
        source,dec = record_from_native(printed)
        stars = {s.pivot:source.rows[30*i:30*i+30] for i,s in enumerate(source.stars)}
        physical = {abs(v):abs(v) for row in printed for v in row}
        for flip in (0,1):
            exterior = {v: int(v <= 60 and v%2 == 0) ^ flip for v in range(1,91)}
            word,cost = complete_literal_word(printed,source.rows,dec,physical,stars,exterior)
            assert cost == 0
            verify_words(printed,(word,),(cost,))
    return tests, reports


if __name__ == "__main__":
    print("Exact per-word fair risk on the complete selected stripe",complete_stripe(),flush=True)
    for k,expected in ((48,540),(96,1081)):
        print("Materialized paired and corrected returns",k,materialized(k,expected),flush=True)
