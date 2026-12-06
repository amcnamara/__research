"""Measure forced third colors, irreducible Horn clauses, and complete numbered SAT words."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import sys

from arbitrary_ternary_clauses_on_independent_square_endpoints import independent_squares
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
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


RAW_FILES = {
    'forced-horn-bare.rows': (32665560,'9a7eaba5d35d1276e0a3a9d661a126c75b9e21a45ab35f1ccf310734c65e6858'),
    'forced-horn-decorated.rows': (42981000,'1e717c8dc6a5028bebc27f9a4d5c38f4f203bf011fe19b1480bad4cdea297cd0'),
}

WORD_HASHES = {
    'forced-horn-bare.rows': ('b84d7e49c79e46bc05219facdf4b2d7f343342cf519fdeb1d21655186e5dc53c',
                              '55b88ef5ddd4dec0c28df896d5c1d5cb5d1c9f24f6c24801e48a5d27ae0e6b2d'),
    'forced-horn-decorated.rows': ('48f5b8a5264dde740f6b2e628af405e6c842966481f936067570f899e6938bef',
                                   '58f315a57263a82a1ed13a002e6e4782138d1ef45122805f4a9e95f155795874'),
}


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
    _,_,_,enc = old_source(9,rows)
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


def signed_gap():
    n = 9
    pos = family(1,extras=False)
    _,m = marks_from_slopes(n,pos)
    a,b = forced_functionals(m)
    colors = [(a>>v & 1) | (2*(b>>v & 1)) for v in range(n)]
    rings = scopes = None
    for negative in (False,True):
        rows = family(1,extras=negative)
        edges,marks,program,enc = old_source(n,rows)
        if rings is None:
            rings = enc.rings
        else:
            enc = binary_ring_reprint(enc.original,allow_repeated_sites=True,ring_orders=rings)
        current = Counter(tuple(sorted(map(abs,row))) for row in enc.rows)
        if scopes is None:
            scopes = current
        assert scopes == current and len(enc.rows) == 83220
        _,price = coherent_word(enc,program,n,edges,marks,colors)
        assert price == 6*negative
        if not negative:
            counts,_,_,_ = ordered_ring_ports(enc)
            fixed = BinaryLowSource(counts).cost(priced_fork_word(counts,1,fixed_basis=True))
            assert fixed >= 1
        print('Matched old scopes, negative, coherent cost and positive greedy loss',
              len(enc.rows),negative,price,fixed,flush=True)
    eps = Fraction(1,2**40)
    mu,c = (Fraction(i,2**57) for i in (405989817103029675,672210690907149225))
    bound = (mu-Fraction(15,2**26)-915*(3*eps+5*eps/(1-eps))-Fraction(45,16)/(1-eps))/c
    assert Fraction(3,8)**8 < bound and 8*75*2774 == 1664400


def signed_gauges():
    _,marks = marks_from_slopes(9,family(1))
    width = 30
    rng = Random(82741)
    for _ in range(8):
        operations = [rng.sample(range(2*width),2) for _ in range(6*width)]
        def mix(x):
            for a,b in operations:
                x ^= (x>>a & 1)<<b
            return x
        origin = rng.getrandbits(2*width)
        holes = []
        for h,color in marks.items():
            a,b = mix(h),mix(h<<width)
            vals = {a: color & 1,b: color>>1,a^b: (color & 1)^(color>>1)}
            rays = list(vals)
            rng.shuffle(rays)
            holes.append({v: vals[v]^((origin&v).bit_count()%2) for v in rays})
        rng.shuffle(holes)
        record = {}
        point = measured_color_solution((),holes,forced_functionals,record)
        assert all(any((point&v).bit_count()%2 != c for v,c in row.items()) for row in holes)
        assert record['forced_outside'] == 1 and record['ternaries'] == 2
    print('Eight scrambled, translated and independently reframed signed 84-plane systems.',flush=True)


def hard_boundary():
    rng = Random(37119)
    exact = perturbed = 0
    for _ in range(32):
        old = [tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,4),3)) for j in range(5)]
        program = independent_squares(old)
        assert program.size <= 13*len(old) and len(program.rows) <= 39*len(old)
        assert max(Counter(v for a,b,_,_ in program.rows for v in (a,b)).values()) <= 8
        def old_loss(word):
            return sum(not any(word[abs(v)] == (v>0) for v in row) for row in old)
        def group_loss(colors):
            return sum(not compatible(colors[a],colors[b],p,q) for a,b,p,q in program.rows)
        first = {v:program.owners.index(v) for v in set(program.owners)}
        for bits in product((0,1),repeat=3):
            word = dict(zip(range(1,4),bits,strict=True))
            colors = program.extend(word)
            assert group_loss(colors) == old_loss(word)
            exact += 1
            for j in range(program.size):
                changed = colors.copy()
                changed[j] ^= rng.randrange(1,4)
                decoded = {v:int(changed[i] == program.directions[i]) for v,i in first.items()}
                assert old_loss(decoded) <= 5*group_loss(changed)
                perturbed += 1
    # Eight conflicting corners. Each of the 24 occurrences gets a separately padded
    # binary implication to its successor. Every original clone has degree five.
    orig = [tuple((3*i+j+1)*(-1 if i>>j & 1 else 1) for j in range(3)) for i in range(8)]
    lower = [(-3*i-j-1,3*((i+1)%8)+j+1,s*(25+3*i+j))
             for i,j,s in product(range(8),range(3),(-1,1))]
    for negative in (False,True):
        rows = list(orig)
        if not negative:
            rows[0] = tuple(-v for v in rows[0])
        old = rows+lower
        program = independent_squares(old)
        word = dict.fromkeys(range(1,49),0)
        colors = program.extend(word)
        price = sum(not compatible(colors[a],colors[b],p,q) for a,b,p,q in program.rows)
        assert price == int(negative)
        print('Padded eight-corner source, original rows, endpoints, square groups and price',
              len(old),program.size,len(program.rows),price,flush=True)
    # Backtrace genuine proper rows on a small input. A failed clause incurs exactly
    # one group with four forbidden private values and exactly one printed loss.
    old = ((1,-2,3),(-1,3,-2))
    encoded = independent_squares(old)
    edges,marks,program,enc = old_source(encoded.size,encoded.rows)
    for bits in product((0,1),repeat=3):
        word = dict(zip((1,2,3),bits,strict=True))
        _,price = coherent_word(enc,program,encoded.size,edges,marks,encoded.extend(word))
        assert price == sum(not any(word[abs(v)] == (v>0) for v in row) for row in old)
    print('Independent endpoint compiler',exact,'exact lifts,',perturbed,
          'individual color edits and eight full costs on',len(enc.rows),'proper clauses.',flush=True)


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
    assert tuple(hashes) == WORD_HASHES[path.name]
    print('Public file entry',path.name,result.costs,hashes,flush=True)


def compare(path,bank_only):
    report = audit_native_file(path,RAW_FILES,'propagated',
                               {'slopes':slope_fork_word,'propagated':forced_fork_word},bank_only)
    assert report['stars'] == 57308
    if not bank_only:
        assert report['prices']['propagated'] == (0,0)
        assert report['digests'] == WORD_HASHES[path.name]
    print('Final raw comparison',path.name,report,flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--emit':
        emit(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--receive':
        receive(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] in ('--bank','--compare'):
        compare(Path(sys.argv[2]), sys.argv[1] == '--bank')
    else:
        logical_checks()
        obstruction_controls()
        signed_gap()
        signed_gauges()
        hard_boundary()
