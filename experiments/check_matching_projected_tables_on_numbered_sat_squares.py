"""Check acquisition of signed matching constraints, their negative signs and the full named words."""

from collections import Counter
from fractions import Fraction
from functools import partial
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

from binary_low_services_on_numbered_sat import BinaryLowSource
from check_balanced_endpoint_slopes_on_numbered_sat import coherent_word, marks_from_slopes
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_propagated_horn_words_on_numbered_sat_squares import old_source, packed_word_digest
from check_signed_fork_cycles_on_numbered_sat import comparison_frames
from endpoint_slopes_from_balanced_numbered_sat_planes import slope_fork_word
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from matching_projected_tables_on_numbered_sat_squares import matched_fork_word, matched_numbered_file, matching_bits
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word
from propagating_color_lines_on_numbered_sat_squares import compatible, forced_fork_word, forced_functionals
from reading_signed_sat_multiplicities_with_two_calibrated_banks import majority_word
from signed_parity_rings_with_ternary_fork_requests import ordered_ring_ports
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


FILES = {
    'matching-bare.rows':(41694360,'0f147f51c27ccfc4e77b4d7a51ba5093f4490a5d7a6274b5e46d12ee573466a7'),
    'matching-decorated.rows':(54861000,'5e907f0deeb1c4683ed18691a2400c73aa98caf715fa2a86382cc6284949904d'),
}
WORD_HASHES = {
    'matching-bare.rows':('2fb91f9a41b0ea2d854aedd6da93ee97d53bdbbc35c5c3555491c06eefdf8624',
                          '39eed5c35a5b75fbd2398f9f9667ba1659d792143091bbf8e7a1fcd58c6da70b'),
    'matching-decorated.rows':('3005d9ff2aacb9a6739c8a0b36327ecd440aeaa110e12751fae839e8ee16e370',
                               '15d4992fd331f1bad15abf62c331122092df771d3a44a101d4a28884f3c57e8b'),
}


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
        wanted = (planted.index(True)+1)%3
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


def scope_and_loss_checks():
    for bits in product(range(2),repeat=3):
        values = [d*b for d,b in zip((1,2,3),bits,strict=True)]
        pairs = sum(not compatible(values[i],values[j],0,0) for i,j in combinations(range(3),2))
        center = min(sum(not compatible(x,v,p,d) for v,p,d in zip(values,(0,0,1),(1,2,3),strict=True))
                     for x in range(4))
        k = sum(bits)
        assert center+pairs == int(k==0)+k*(k-1)//2
    t = 3
    scopes = rings = None
    for negative in (False,True):
        n,rows = cubic_tables(t,negative)
        edges,marks,program,encoding = old_source(n,rows)
        if rings is None:
            rings = encoding.rings
        else:
            encoding = binary_ring_reprint(encoding.original,allow_repeated_sites=True,ring_orders=rings)
        support = Counter(tuple(sorted(map(abs,row))) for row in encoding.rows)
        if scopes is not None:
            assert support == scopes
        scopes = support
        assert len(encoding.rows) == 47340*t
        assert len(encoding.original) == 1578*t and len(rows) == 21*t
        # Reconstruct all private square and ring bits, including the free centers.
        values = [(bit%3+1)*int(bit%3 == bit//3%3) for bit in range(3*t)] + [0]*(3*t)
        for center in range(4*t,6*t):
            neighborhood = [(v,p,q) for u,v,p,q in rows if u == center]
            values[center] = min(range(4),key=lambda x:sum(not compatible(x,values[v],p,q)
                                                           for v,p,q in neighborhood))
        _,price = coherent_word(encoding,program,n,edges,marks,values)
        assert price == (t if negative else 0)
        print('Identical unsigned proper scopes; signed source and coherent loss',len(encoding.rows),negative,price,flush=True)

    for t in (3,6,9):
        _,rows = cubic_tables(t)
        for color in range(3):
            values = [(b%3+1)*int(b%3 == color) for b in range(3*t)]
            pair_errors = sum(not compatible(values[u],values[v],p,q) for u,v,p,q in rows if max(u,v)<3*t)
            assert pair_errors >= t//3
    eps = Fraction(1,2**40)
    mu,c = (Fraction(i,2**57) for i in (405989817103029675,672210690907149225))
    threshold = (mu-Fraction(15,2**26)-915*(3*eps+5*eps/(1-eps))-Fraction(45,16)/(1-eps))/c
    assert Fraction(3,8)**8 < threshold and 8*75*1578 == 946800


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
    from hashlib import file_digest
    clauses,digest = FILES[path.name]
    with path.open('rb') as stream:
        assert file_digest(stream,'sha256').hexdigest() == digest and path.stat().st_size == 12*clauses
    pair = matched_numbered_file(path,4)
    assert pair.costs == (0,0)
    hashes = tuple(packed_word_digest(w) for w in pair.words)
    assert hashes == WORD_HASHES[path.name]
    print('Received',path.name,pair.method,pair.costs,hashes,flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--emit':
        emit(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--receive':
        receive(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] in ('--bank','--compare'):
        from check_signed_cocircuit_extensions_on_numbered_sat import audit_native_file
        audit_native_file(Path(sys.argv[2]),FILES,'matching',
                          {'matching':matched_fork_word,'propagated':forced_fork_word,'slopes':slope_fork_word},
                          sys.argv[1]=='--bank')
    elif sys.argv[1:] == ['--proper']:
        proper_checks()
        scope_and_loss_checks()
    else:
        truth_checks()
        geometry_checks()
