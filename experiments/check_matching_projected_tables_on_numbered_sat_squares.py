"""Check acquisition of signed matching constraints, their negative signs and the full named words."""

from collections import Counter
from functools import partial
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

from binary_low_services_on_numbered_sat import BinaryLowSource
from check_balanced_endpoint_slopes_on_numbered_sat import marks_from_slopes
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_propagated_horn_words_on_numbered_sat_squares import old_source, packed_word_digest
from check_signed_fork_cycles_on_numbered_sat import comparison_frames
from endpoint_slopes_from_balanced_numbered_sat_planes import slope_fork_word
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from matching_projected_tables_on_numbered_sat_squares import matched_fork_word, matched_numbered_file, matching_bits
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word
from propagating_color_lines_on_numbered_sat_squares import forced_fork_word, forced_functionals
from reading_signed_sat_multiplicities_with_two_calibrated_banks import majority_word
from signed_parity_rings_with_ternary_fork_requests import ordered_ring_ports


def numbered_squares(scopes, flips, guard_scopes):
    """The three entries of each scope have directions 1, 2, 3."""
    edges = 1+max(max(scope) for scope in scopes)
    rows = []
    for i, group in enumerate(guard_scopes):
        for bit, direction in group:
            rows.extend(((bit,edges+i,0,0),(bit,edges+i,direction,0),(bit,edges+i,0,direction)))
    for v,(scope,signs) in enumerate(zip(scopes,flips,strict=True)):
        for i,j in combinations(range(3),2):
            rows.append((scope[i],scope[j],(i+1)*signs[i],(j+1)*signs[j]))
        center = edges+len(guard_scopes)+v
        rows.extend((center,bit,p,(i+1)*(1-signs[i]))
                    for i,(bit,p) in enumerate(zip(scope,(0,0,1),strict=True)))
    return edges+len(guard_scopes)+len(scopes),rows


def cubic_tables(t,negative=False):
    left = [tuple(3*i+d for d in range(3)) for i in range(t)]
    right = [tuple(3*((j-d)%t)+d for d in range(3)) for j in range(t)]
    masks = []
    for j,scope in enumerate(right):
        # This choice is used only by the producer to specify signed demands.
        planted = tuple(bit%3 == (bit//3)%3 for bit in scope)
        wanted = (j+1)%3
        masks.append((1,1,1) if negative else tuple(int(b)^(i==wanted) for i,b in enumerate(planted)))
    guards = [[(bit,i+1) for i,bit in enumerate(scope)] for scope in left]
    return numbered_squares(left+right,[(0,0,0)]*t+masks,guards)


def small_tables():
    # Two exact-one factors share a bit in opposite polarities and have four
    # other bits on their boundary. Both possibilities for the shared bit extend.
    return numbered_squares([(0,1,2),(0,3,4)],[(0,0,0),(1,0,0)],
                            [[(0,1),(1,2),(2,3),(3,2),(4,3)]])


def truth_checks():
    rng = Random(19)
    for _ in range(4096):
        tests = {}
        for scope in ((3,2,1),(2,4,5)):
            p = rng.randrange(2)
            tests[scope] = {w for w in product(range(2),repeat=3) if rng.randrange(2) and sum(w)%2 == p}
        tests[2,1] = {w for w in product(range(2),repeat=2) if rng.randrange(2)}
        permitted = {w for w in product(range(2),repeat=5)
                     if all(tuple(w[i-1] for i in scope) in rows for scope,rows in tests.items())}
        try:
            word = matching_bits(5,tests)
        except ValueError:
            assert not permitted
        else:
            assert tuple(word[i] for i in range(1,6)) in permitted
    print('4096 exact signed and open-port matching comparisons')


def geometry_checks():
    for t in (3,6,9):
        for negative in (False,True):
            n,rows = cubic_tables(t,negative)
            _,marks = marks_from_slopes(n,rows)
            try:
                forced_functionals(marks)
            except ValueError as exc:
                assert 'Horn' in str(exc)
            else:
                raise AssertionError('the earlier Horn reader accepted an exact-one factor')
            record = {}
            try:
                f,g = forced_functionals(marks,record,fit_tables=partial(matching_bits,record=record))
            except ValueError as exc:
                assert negative and 'no perfect matching' in str(exc),(negative,exc)
            else:
                assert not negative and record['factors'] == 2*t and record['shared_bits'] == 3*t
                assert all(((f&h).bit_count()%2 | 2*((g&h).bit_count()%2)) != mark for h,mark in marks.items())
                print('Signed cubic matching',t,record,flush=True)


def proper_checks():
    for n,rows in (small_tables(),cubic_tables(3)):
        *_,encoding = old_source(n,rows)
        counts,*_ = ordered_ring_ports(encoding)
        source = BinaryLowSource(Counter(counts))
        record = {}
        new = matched_fork_word(counts,record)
        assert new is not None and source.cost(new) == 0
        for callback in (forced_fork_word,slope_fork_word):
            try:
                candidate = callback(counts)
            except ValueError:
                continue
            assert candidate is None or source.cost(candidate) > 0
        previous = {'fixed':priced_fork_word(counts,1,fixed_basis=True),
                    'request':distinct_or_safe_word(counts),'majority':majority_word(counts.elements())}
        print('Recovered proper factors',len(encoding.rows),record,
              {name:source.cost(word) for name,word in previous.items()},flush=True)


def emit(folder,seed,repeats):
    n,rows = small_tables()
    *_,encoding = old_source(n,rows)
    def centers(counts):
        return {'request':distinct_or_safe_word(counts)}
    frames,_ = comparison_frames(encoding,centers,None,seed,repeats,'request')
    raw = ordinary_rows(tuple(enumerate(frames)))
    for decorated in (False,True):
        path = folder/('matching-'+('decorated' if decorated else 'bare')+'.rows')
        print('Original',path.name,len(frames),len(raw)*(25 if decorated else 19),
              write_native(path,raw,decorated),flush=True)


def receive(path):
    pair = matched_numbered_file(path,4)
    assert pair.costs == (0,0)
    print('Received',path.name,pair.method,pair.costs,[packed_word_digest(w) for w in pair.words],flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--emit':
        emit(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--receive':
        receive(Path(sys.argv[2]))
    elif sys.argv[1:] == ['--proper']:
        proper_checks()
    else:
        truth_checks()
        geometry_checks()
