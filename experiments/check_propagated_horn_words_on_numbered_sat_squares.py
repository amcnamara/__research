"""Measure forced third colors, irreducible Horn clauses, and complete numbered SAT words."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
import sys

from arbitrary_ternary_clauses_on_independent_square_endpoints import independent_squares
from affine_tables_after_signed_fork_cycles import extend_fork_assignment, lift_fork_bits
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_balanced_endpoint_slopes_on_numbered_sat import coherent_word, evaluate, marks_from_slopes
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_signed_cocircuit_extensions_on_numbered_sat import audit_native_file, signed_program
from check_signed_fork_cycles_on_numbered_sat import comparison_frames
from endpoint_slopes_from_balanced_numbered_sat_planes import complete_square_colors, slope_fork_word, square_presentation
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word, read_domains
from propagating_color_lines_on_numbered_sat_squares import (
    compatible, endpoint_tables, forced_fork_word, forced_functionals, forced_numbered_file, independent_endpoint_word,
)
from signed_cocircuits_on_numbered_sat_fork_planes import measured_color_solution, packed_calibrated_words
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

COUPLED_FILES = {
    'permutations-bare.rows': (24567000,'2ec227ec874e8afd92217be92e84066058a549b0d4e21ab957a899d8098c2261'),
    'permutations-decorated.rows': (32325000,'f882a346abcb3298223fa813e58f3e08ba569cc4b023880fe8434fbb64803157'),
}

DIAMOND_WORDS = {
    'permutations-bare.rows': ('c39c29be03fb8b84f146a1769f437e75cc45cab18ff93abade10eda29bc2cdf0',
                               'bc47a5c02410a3538af9070a34edaf5e597dfe4ee8b1f1cc3d490943d6404412'),
    'permutations-decorated.rows': ('36dbf5e3cd140cd15ef99ec6b6f0b3bd78204163c5fcfc8c640b8645b2302fd4',
                                    '3c160402cc22434aeeaeb8c3da5df86c5dabd7c27a580a100cf071f6cdb6a531'),
}

DIAMOND_BANK_WORDS = {
    'permutations-bare.rows': ('03bd4929b6345129dcca5271b46172efd1965910f4591a9e7fdd695939e90aea',
                               '92c74c1ce2fe5cbca153fb3c600c3c938a3e1892b3655935b1ff243b613f35a8'),
    'permutations-decorated.rows': ('a05e644eb9847d9a683426bbefefc5ce477205474c76e99eabfc528b478adaae',
                                    '4ca8db0dbecf9701aff842ec45696de65b2a5b688860c1c3a7bfb0ef72cd4085'),
}

DIAMOND_CONSTANT_WORDS = {
    'permutations-bare.rows': ('569873079df0a420afb4127c22d9b3c343904665d81f3a0e8403c16b3fdc73b9',
                               'b37cad540b9ca362ffff7a421ccae8bdaed7add30b20834d3e4f0da171d2af94'),
    'permutations-decorated.rows': ('ad7ae789dee1790d2e59bffa16c2a9c93ad970718aecc8e67699ba7c209294d1',
                                    '6f80e78b0b6e760588e8371d66e4df47505991cc9b015b3e96670d27893e3f39'),
}

BOUNDARY_CONTROL = {
    'coupled-bare.rows': (34184040,'f1ddbcb464c9c11967f887b310b6a8fe2e2b788ef164769ccdac148bb3c04ea4',
                          ('016ae533ae00e6ffde3fce24e5020a73622f0bf4309cf98f572ea9d9b577e1dd',
                           '6a7e38731edd1b41b8e695b4948af01261ab84634e8d27ac39cb86605d96a3a9')),
    'coupled-decorated.rows': (44979000,'1dd26821a586879630486594732b1329cb339ead44044cb7d801dbde22da14a0',
                               ('83bcb8275187b1bac6f54cca4a7d5fcf0ac1a936a72b07e8ee0ec6b10e04c2e9',
                                'b4991a71947c8f65d1b33ef5509790d83c18221ec7c31de4c17589c0536d7db4')),
    'parity-bare.rows': (41940600,'174ff73eb99817c19b16f5b1239f815460d43475f865c53ccc2c8496ee55b4a3',
                         ('f60dd8854ae0e47c03c193bd31c1d57b7ed0a7bce52a32723715090cc72e7c1d',
                          '062a3a8449885fabe3996ae64e95d82169e3199056dc016dafa53c1fcc645c5c')),
    'parity-decorated.rows': (55185000,'596a0d9fad17b68e5c307e087e7d543102bf410f4f74e9138d58bb22c2f178bc',
                              ('f096a4365a6894fee201e40923d48d8a5cd21b8567e5cf6d342b01c1179bb8e1',
                               'c161c611c5c3d2f19cc638721b29a003dc197f630053e2ae51d8f62bebf49f74')),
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


def boundary_sources():
    base = family(1)
    return {
        'coupled': (9,base+[(7,8,0,0)],'two free colors'),
        'parity': (11,base+[(h,w,p,q) for h,values in ((9,(0,2,0)),(10,(0,0,3))) for w,p,q
                             in zip((1,3,5),(0,0,1),values,strict=True)],'no common Horn'),
    }


def permutation_control():
    shifts = (1,0,3,2)
    edges = ((0,1,None),(1,2,None),(1,3,None),(2,0,(1,2)),(3,0,(2,3)))
    rows = []
    for u,v,swap in edges:
        transform = list(range(4))
        if swap:
            a,b = swap
            transform[a],transform[b] = transform[b],transform[a]
        gains = tuple(transform[x^shifts[u]]^shifts[v] for x in range(4))
        target = set(enumerate(gains))
        masks = [(p,q) for p,q in product(range(4),repeat=2)
                 if all(compatible(x,y,p,q) for x,y in target)]
        def relation(group):
            return {(x,y) for x,y in product(range(4),repeat=2)
                    if all(compatible(x,y,p,q) for p,q in group)}
        chosen = next(group for k in range(1,len(masks)+1) for group in combinations(masks,k)
                      if relation(group) == target)
        rows.extend((u,v,p,q) for p,q in chosen)
    assert [x for x in product(range(4),repeat=4) if evaluate(x,rows)] == [shifts]
    return 4,rows,'two free colors'


def permutation_root_words(domains,tables):
    """Apply the archived bijective-edge contraction to the connected four-color control."""
    adjacent = {v: [] for v in domains}
    for (a,b),table in tables.items():
        forward = dict(table)
        reverse = {y:x for x,y in table}
        assert len(forward) == len(reverse) == len(table) == 4
        adjacent[a].append((b,forward))
        adjacent[b].append((a,reverse))
    root = min(domains)
    solutions = []
    for start in domains[root]:
        seen = {root:start}
        frontier = [root]
        while frontier:
            site = frontier.pop()
            for other,gain in adjacent[site]:
                if other not in seen:
                    seen[other] = gain[seen[site]]
                    frontier.append(other)
        assert len(seen) == len(domains)
        if all((seen[a],seen[b]) in table for (a,b),table in tables.items()):
            solutions.append(seen)
    return solutions


def obstruction_controls():
    for n,rows,reason in boundary_sources().values():
        _,marks = marks_from_slopes(n,rows)
        try:
            forced_functionals(marks)
        except ValueError as exc:
            assert reason in str(exc),(reason,str(exc))
        else:
            raise AssertionError('hostile extension admitted the structured reader')
        # Enumerate the three binary variables; each free endpoint can then be tested locally.
        satisfying = []
        admitted = set()
        for bits in product((0,1),repeat=3):
            center = [1,bits[0],0,2*bits[1],0,3*bits[2],2]
            for extra in product(range(4),repeat=n-7):
                word = center + list(extra)
                if evaluate(word,rows):
                    admitted.add(bits)
                    satisfying = word
                    break
        assert satisfying
        if reason == 'no common Horn':
            assert admitted == {bits for bits in product((0,1),repeat=3) if sum(bits)%2 == 1}
        edges,marks,program,enc = old_source(n,rows)
        _,price = coherent_word(enc,program,n,edges,marks,satisfying)
        assert price == 0
        print('Rejected satisfiable geometry',reason,len(enc.rows),price,flush=True)


def large_free_neighborhoods():
    for t in (1,2,3,8):
        degree = 3*t
        center = 2*degree
        rows = []
        for i in range(degree):
            d = 1+i%3
            rows.extend((i,degree+i,p,q) for p,q in ((0,0),(d,0),(0,d)))
            rows.append((degree+i,degree+(i+1)%degree,0,0))
            rows.append((center,i,(0,0,1)[i%3],d))
        _,marks = marks_from_slopes(center+1,rows)
        record = {}
        a,b = forced_functionals(marks,record)
        colors = [(a>>i & 1) | (2*(b>>i & 1)) for i in range(center+1)]
        assert evaluate(colors,rows)
        assert record['free'] == 1 and record['arity'] == 3 and record['ternaries'] == t**3
        if t == 2:
            *_,proper = old_source(center+1,rows)
            counts,_,_,_ = ordered_ring_ports(proper)
            decoded = {}
            old_word = forced_fork_word(counts,decoded)
            assert decoded['free'] == 1 and decoded['ternaries'] == t**3
            assert BinaryLowSource(counts).cost(old_word) == 0
            print('High-degree signed proper input',len(proper.rows),'clauses, zero loss',flush=True)
        if t <= 3:
            for bits in product((0,1),repeat=degree):
                actual = any(all(compatible(c,(1+i%3)*bit,(0,0,1)[i%3],1+i%3)
                                 for i,bit in enumerate(bits)) for c in range(4))
                assert actual == any(all(bits[i::3]) for i in range(3))
        print('Free degree, measured ternaries and zero-price color word',degree,t**3,flush=True)
    # Arbitrary relations can allow three of four colors after a false bit and need all four neighbors.
    domains = {**dict.fromkeys(range(4),(0,1)),4:(0,1,2,3)}
    tables = {(i,4): {(b,c) for b,c in product(range(2),range(4)) if b or c!=i} for i in range(4)}
    record = {}
    answer = independent_endpoint_word(domains,tables,record)
    assert record['arity'] == 4 and any(answer[i] for i in range(4))


def permutation_baseline():
    n,rows,_ = permutation_control()
    _,marks = marks_from_slopes(n,rows)
    vertices,squares = square_presentation(marks)
    domains,tables = endpoint_tables(vertices,squares)
    root_words = permutation_root_words(domains,tables)
    assert len(root_words) == 1
    a,b = complete_square_colors(marks,squares,root_words[0])
    colors = [(a>>i & 1) | (2*(b>>i & 1)) for i in range(n)]
    assert evaluate(colors,rows)
    print('Bijection transport on the measured diamond',len(tables),'edges, four starts, one full word',colors,flush=True)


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


def packed_word_digest(word):
    digest = sha256(word.source_bits)
    digest.update(bytes(1))  # The named anchor is fixed to zero.
    digest.update(word.private_bits.ravel())
    return digest.hexdigest()


def receive(path):
    result = forced_numbered_file(path,4)
    assert result.costs == (0,0)
    hashes = [packed_word_digest(word) for word in result.words]
    assert tuple(hashes) == WORD_HASHES[path.name]
    print('Public file entry',path.name,result.costs,hashes,flush=True)


def boundary_files(folder,kind):
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    n,rows,reason = permutation_control() if kind == 'permutations' else boundary_sources()[kind]
    *_,source = old_source(n,rows)
    def donor(counts):
        return {'request':distinct_or_safe_word(counts)}
    frames,_ = comparison_frames(source,donor,None,1,40 if kind == 'permutations' else 1,'request')
    raw = ordinary_rows(tuple(enumerate(frames)))
    del frames,source
    paths = []
    for decorated in (False,True):
        path = folder/(kind+('-decorated.rows' if decorated else '-bare.rows'))
        fingerprint = write_native(path,raw,decorated)
        count = len(raw)*(25 if decorated else 19)
        if path.name in BOUNDARY_CONTROL:
            assert (count,fingerprint) == BOUNDARY_CONTROL[path.name][:2]
        if path.name in COUPLED_FILES:
            assert (count,fingerprint) == COUPLED_FILES[path.name]
        print('Boundary input',path.name,count,fingerprint,flush=True)
        paths.append(path)
    del raw

    def finite_word(counts):
        def solve(formula):
            data = read_domains(formula)
            if data is None:
                return None
            names,fixed,equations,holes = data
            def exact(marks,record):
                vertices,squares = square_presentation(marks)
                domains,tables = endpoint_tables(vertices,squares)
                try:
                    independent_endpoint_word(domains,tables)
                except ValueError as exc:
                    assert reason in str(exc),(reason,str(exc))
                else:
                    raise AssertionError('the measured hostile input satisfied the structured tests')
                size = prod(map(len,domains.values()))
                if size > 4096:
                    raise ValueError('finite enumeration witness exceeds its declared cap')
                granted = permutation_root_words(domains,tables) if kind == 'permutations' else None
                for values in product(*(domains[v] for v in vertices)):
                    word = dict(zip(vertices,values,strict=True))
                    if all((word[a],word[b]) in table for (a,b),table in tables.items()):
                        if granted is not None:
                            assert granted == [word]
                        print('Received finite alternative',kind,size,'color tuples;',reason,flush=True)
                        return complete_square_colors(marks,squares,word)
                raise ValueError('no compatible finite alternative')
            point = measured_color_solution(equations,holes,exact)
            return lift_fork_bits(formula,names,fixed,point)
        return extend_fork_assignment(counts,solve)

    for path in paths:
        wire = PackedNative(path)
        pair = next(packed_calibrated_words(wire,{'finite complete enumeration':finite_word}))
        assert pair.block_length is None and pair.costs == (0,0)
        hashes = [packed_word_digest(word) for word in pair.words]
        if path.name in BOUNDARY_CONTROL:
            assert tuple(hashes) == BOUNDARY_CONTROL[path.name][2]
        if path.name in DIAMOND_WORDS:
            assert tuple(hashes) == DIAMOND_WORDS[path.name]
        print('Boundary physical words',path.name,len(wire.raw.stars),pair.costs,hashes,flush=True)
        del wire,pair


def compare(path,bank_only):
    report = audit_native_file(path,RAW_FILES,'propagated',
                               {'slopes':slope_fork_word,'propagated':forced_fork_word},bank_only)
    assert report['stars'] == 57308
    if bank_only:
        assert report['bank'] == (1,(9432,9432))
    else:
        expected = {'signed quadruples':162105,'fixed':15,'minimum':162105,'common':162105,
                    'marked':162105,'unmarked':162105,'request':1097,'majority':1240,
                    'slopes':162105,'propagated':0}
        assert report['prices'] == {label:(cost,cost) for label,cost in expected.items()}
        assert 16*9432 < 45*report['stars'] < 16*expected['slopes']
        assert report['digests'] == WORD_HASHES[path.name]
    print('Final raw comparison',path.name,report,flush=True)


def previous_permutation_reader(path,bank_only):
    report = audit_native_file(path,COUPLED_FILES,'propagated',
                               {'slopes':slope_fork_word,'propagated':forced_fork_word},bank_only)
    if bank_only:
        assert report['bank'] == (1,(6684,6684))
    else:
        expected = {'signed quadruples':132164,'fixed':10,'minimum':132164,'common':132164,
                    'marked':132164,'unmarked':132164,'request':14488,'majority':914,
                    'slopes':132164,'propagated':132164}
        assert report['prices'] == {label:(cost,cost) for label,cost in expected.items()}
        best = min((report['prices'][m] for m in ('propagated','slopes')),key=lambda c: (max(c),sum(c)))
        assert best == (132164,132164) and 16*6684 < 45*report['stars'] < 16*min(best)
        print('Best prior forced-color reader',path.name,best,'cutoff',Fraction(45*report['stars'],16),flush=True)
    print('Coupled prior report',path.name,report,flush=True)


def coupled_printer_agreement(folder):
    """Verify the identical signed public input to every old-word callback on the two files."""
    import numpy as np
    from hashlib import file_digest
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    reference = None
    for name,(clauses,digest) in COUPLED_FILES.items():
        path = folder/name
        with path.open('rb') as stream:
            assert file_digest(stream,'sha256').hexdigest() == digest
        wire = PackedNative(path)
        assert len(wire.rows) == clauses and len(wire.raw.stars) == 43100
        if reference is None:
            reference = wire.ordinary.copy()
        else:
            assert np.array_equal(reference,wire.ordinary)
        exterior = dict.fromkeys(map(int,np.unique(np.abs(wire.ordinary[:,1:]))),0)
        for flip in (0,1):
            word,cost = wire.word(exterior,flip)
            assert cost == 132164
            fingerprint = packed_word_digest(word)
            assert fingerprint == DIAMOND_CONSTANT_WORDS[name][flip]
            print('Coupled constant',name,flip,cost,fingerprint,flush=True)
        del wire,word
    print('Both printers recovered the same',len(reference),'signed rows, in the same order.',flush=True)


def selected_diamond_bank(folder):
    """Replay the winning divisor of the complete bank search on both named clause files."""
    from hashlib import file_digest
    import numpy as np
    from bank_conflicts_on_received_numbered_sat_stars import fit_bank_conflicts
    from direct_native_costs_on_pooled_numbered_sat_stars import pool_stars
    from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    reference = None
    for name,(clauses,digest) in COUPLED_FILES.items():
        path = folder/name
        with path.open('rb') as stream:
            assert file_digest(stream,'sha256').hexdigest() == digest
        wire = PackedNative(path)
        assert len(wire.rows) == clauses
        if reference is None:
            reference = wire.ordinary.copy()
            (_,quotient), = full_block_quotients(wire.raw,(1,))
            coords = quotient.coordinates
            stars = (wire.raw.rows[30*i:30*(i+1)] for i in range(len(wire.raw.stars)))
            factors = pool_stars(((star,1) for star in stars),coords,keep_bank_order=True)
            fit = fit_bank_conflicts(factors)
            assert fit is not None
            names = np.unique(np.abs(wire.ordinary[:,1:]))
            exterior = {int(v): fit.word[coords[v][0]] ^ coords[v][1] for v in names}
            del quotient,coords,factors,fit
        else:
            assert np.array_equal(reference,wire.ordinary)
        for flip in (0,1):
            word,cost = wire.word(exterior,flip)
            assert cost == 6684 and 16*cost < 45*len(wire.raw.stars)
            fingerprint = packed_word_digest(word)
            assert fingerprint == DIAMOND_BANK_WORDS[name][flip]
            print('Complete winning bank',name,flip,cost,fingerprint,flush=True)
        del word,wire


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--emit':
        emit(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--receive':
        receive(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] in ('--bank','--compare'):
        compare(Path(sys.argv[2]), sys.argv[1] == '--bank')
    elif len(sys.argv) == 4 and sys.argv[1] == '--boundary-files':
        boundary_files(Path(sys.argv[2]),sys.argv[3])
    elif len(sys.argv) == 3 and sys.argv[1] in ('--prior-coupled','--bank-coupled'):
        previous_permutation_reader(Path(sys.argv[2]),sys.argv[1]=='--bank-coupled')
    elif len(sys.argv) == 3 and sys.argv[1] == '--same-coupled-input':
        coupled_printer_agreement(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--selected-diamond-bank':
        selected_diamond_bank(Path(sys.argv[2]))
    elif sys.argv[1:] == ['--free-degree']:
        large_free_neighborhoods()
    elif sys.argv[1:] == ['--coupled-baseline']:
        permutation_baseline()
    else:
        logical_checks()
        obstruction_controls()
        signed_gap()
        signed_gauges()
        hard_boundary()
        large_free_neighborhoods()
        permutation_baseline()
