"""Measure forced third colors, irreducible Horn clauses, and complete numbered SAT words."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import sys

from binary_low_services_on_numbered_sat import BinaryLowSource
from check_balanced_endpoint_slopes_on_numbered_sat import coherent_word, evaluate, marks_from_slopes
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_signed_cocircuit_extensions_on_numbered_sat import audit_native_file, signed_program
from check_signed_fork_cycles_on_numbered_sat import comparison_frames
from endpoint_slopes_from_balanced_numbered_sat_planes import slope_fork_word, slope_functionals
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word
from propagating_color_lines_on_numbered_sat_squares import (
    compatible, forced_fork_word, forced_functionals, forced_numbered_file,
)
from signed_cocircuits_on_numbered_sat_fork_planes import measured_color_solution
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings, ordered_ring_ports


def family(k, *, extras=None):
    rows = []
    for i in range(k):
        v = 9*i
        for j,d in ((0,1),(2,2),(4,3)):
            a,b = v+j,v+j+1
            rows.extend(((a,b,0,0),(a,b,0,d),(a,b,d,0)))
        rows.extend((v+2,v+4,p,q) for p,q in ((0,3),(2,0),(0,0)))
        for h,ends,allowed in (
            (6,(v,v+2,v+4),(1,2,3)),
            (7,(v+1,v+3,v+5),(1,2,3)),
            (8,(v+1,9*((i+1)%k)+3,9*((i+2)%k)+5),(1,0,0)),
        ):
            rows.extend((v+h,w,p,q) for w,p,q in zip(ends,(0,0,1),allowed,strict=True))
    if extras is not None:
        for i in range(k):
            rows.extend((9*i,9*i+1,p,q) for p,q in
                        (product(range(4),repeat=2) if extras else [(0,0)]*16))
    return rows


def old_source(n,rows):
    edges,marks = marks_from_slopes(n,rows)
    program = signed_program(n,edges,marks,197)
    return edges,marks,program,guarded_request_rings(program.n,program.body)


def logical_checks():
    for d in (1,2,3):
        result = {(x,y) for x,y in product(range(4),repeat=2)
                  if all(compatible(x,y,p,q) for p,q in ((0,0),(0,d),(d,0)))}
        assert result == set(product((0,d),repeat=2))
    for bits in product(range(2),repeat=3):
        colors = [c for c in range(4) if all(compatible(c,d*b,p,d)
                  for d,b,p in zip((1,2,3),bits,(0,0,1),strict=True))]
        assert bool(colors) == any(bits)
        if bits == (1,0,0):
            assert colors == [2]
    rows = family(1)
    edges,marks,program,enc = old_source(9,rows)
    counts,_,_,_ = ordered_ring_ports(enc)
    source = BinaryLowSource(counts)
    stats = {}
    new = forced_fork_word(counts,stats)
    assert stats['arity'] == 3 and stats['ternaries'] == stats['horn_heads'] == 2
    assert stats['forced_outside'] == 1 and stats['free'] == 2
    assert source.cost(new) == 0
    fixed = source.cost(priced_fork_word(counts,1,fixed_basis=True))
    old = source.cost(distinct_or_safe_word(counts))
    assert fixed >= 1
    try:
        slope_fork_word(counts)
    except ValueError as exc:
        assert 'no compatible selection' in str(exc)
    else:
        raise AssertionError('two observed colors unexpectedly solved the guard')
    print('Literal proper losses, new/fixed/request',len(enc.rows),(0,fixed,old),stats,flush=True)
    feasible = sum(evaluate(colors,rows) for colors in product(range(4),repeat=9))
    assert feasible > 0
    for k in (2,5,11):
        _,m = marks_from_slopes(9*k,family(k))
        record = {}
        first,second = forced_functionals(m,record)
        assert all(((first&h).bit_count()%2 | 2*((second&h).bit_count()%2)) != b for h,b in m.items())
        assert record['free'] == 2*k and record['forced_outside'] == k and record['ternaries'] == 2*k
        print('Growing connected cubic clause incidence',k,record,flush=True)
    print('Unrestricted endpoint solutions on the finite input',feasible,flush=True)


def obstruction_controls():
    base = family(1)
    for n,rows,reason in (
        (9,base+[(7,8,0,0)],'two free colors'),
        (11,base+[(h,w,p,q) for h,values in ((9,(0,2,0)),(10,(0,0,3))) for w,p,q
                   in zip((1,3,5),(0,0,1),values,strict=True)],'no common Horn'),
    ):
        _,marks = marks_from_slopes(n,rows)
        try:
            forced_functionals(marks)
        except ValueError as exc:
            assert reason in str(exc),(reason,str(exc))
        else:
            raise AssertionError('hostile extension admitted the structured reader')
        # Enumerate the three binary variables; each free endpoint can then be tested locally.
        satisfying = []
        for bits in product((0,1),repeat=3):
            center = [1,bits[0],0,2*bits[1],0,3*bits[2],2]
            for extra in product(range(4),repeat=n-7):
                word = center + list(extra)
                if evaluate(word,rows):
                    satisfying = word
                    break
            if satisfying:
                break
        assert satisfying
        edges,marks,program,enc = old_source(n,rows)
        _,price = coherent_word(enc,program,n,edges,marks,satisfying)
        assert price == 0
        print('Rejected satisfiable geometry',reason,len(enc.rows),price,flush=True)


def emit(folder,seed,repeats):
    *_,enc = old_source(9,family(1))
    def fits(counts):
        return {'forced': forced_fork_word(counts),'request': distinct_or_safe_word(counts)}
    frames,measures = comparison_frames(enc,fits,'forced',seed,repeats,'request')
    raw = ordinary_rows(tuple(enumerate(frames)))
    print('Measured generator old rows, native stars and signed marker score',len(enc.rows),len(frames),measures,flush=True)
    for decorated in (False,True):
        path = folder / ('forced-horn-'+('decorated' if decorated else 'bare')+'.rows')
        print('Emitted',path.name,len(raw)*(25 if decorated else 19),write_native(path,raw,decorated),flush=True)


def receive(path):
    result = forced_numbered_file(path,4)
    assert result.costs == (0,0)
    hashes = []
    for w in result.words:
        digest = sha256(w.source_bits)
        digest.update(bytes(1))
        digest.update(w.private_bits.ravel())
        hashes.append(digest.hexdigest())
    print('Public file entry',path.name,result.costs,hashes,flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--emit':
        emit(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--receive':
        receive(Path(sys.argv[2]))
    else:
        logical_checks()
        obstruction_controls()
