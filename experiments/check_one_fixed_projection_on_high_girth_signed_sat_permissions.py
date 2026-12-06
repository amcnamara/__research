"""Check majority boxes, both sign endpoints, named permission positions and ordinary girth."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import comb
from struct import Struct

from check_binary_rank_selectors_on_both_affine_sat_restrictions import certificate, fixture, read_packets
from first_negations_on_pure_ternary_affine_sat import Check, solve_equations
from high_girth_near_parity_gap import girth
from majority_projections_on_raw_high_girth_sat_permissions import (
    LOCAL, SHEETS, descend_word, eight_corners, fano_lines, permission_owner, sign_row, two_polarities,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import row_holds
from three_named_cells_in_a_proper_sat_permission_grid import permission_index


def rectangle_minima():
    half = 6
    choices = [sum(1 << j for j in S) for S in combinations(range(SHEETS),half)]
    minima = [121,121]
    shapes = 0
    for a in choices:
        shifts = [((a << j) | (a >> (SHEETS-j))) & ((1 << SHEETS)-1) for j in range(SHEETS)]
        if min(shifts) != a:
            continue
        shapes += 1
        for b in choices:
            bins = [[0]*SHEETS for _ in range(2)]
            for x,y,z,color in LOCAL:
                if a >> x & b >> y & 1:
                    bins[color][z] += 1
            for color,counts in enumerate(bins):
                minima[color] = min(minima[color], sum(sorted(counts)[:half]))
    # Simultaneous translations of all three sets preserve the difference colors.
    assert shapes*SHEETS == len(choices) and min(minima)>0
    return len(choices)**3, shapes*len(choices), minima


def fano_permissions():
    lines = fano_lines()
    old = [sign_row(line,corner) for line in lines for corner in (0,7)]
    rows = list(two_polarities(lines))
    assert len(rows) == 847 and len({permission_index(77,row) for _,row in rows}) == len(rows)
    assert girth([tuple(map(abs,row)) for _,row in rows]) == 6
    assert girth([tuple(map(abs,row)) for row in old]) == 4
    degrees = Counter(abs(v) for _,row in rows for v in row)
    assert len(degrees)==77 and set(degrees.values())=={33}
    violations = []
    hist = Counter(j for j,_ in rows)
    for w in range(128):
        bits = [int(w >> (j//SHEETS) & 1) for j in range(77)]
        raw = sum(bit << j for j,bit in enumerate(bits))
        faults = Counter(j for j,row in rows if not row_holds(row,raw))
        original = sum(1 << j for j,row in enumerate(old) if not row_holds(row,w))
        assert faults == {j:m for j,m in hist.items() if original >> j & 1}
        assert descend_word(bits,1)==w
        violations.append(original)
    # All required is the unique bad subpermission mask. Each single release has a named word.
    for allowed in range(1 << 14):
        assert any(not (fail & ~allowed) for fail in violations) == bool(allowed)
    # Read all original coordinate bytes on two opposite one-release frontiers.
    files = []
    for allowed in (0,1,2):
        raw = bytearray([1])*(8*comb(77,3))
        for j,row in rows:
            raw[permission_index(77,row)] = allowed >> j & 1
        files.append(raw)
    assert sum(a!=b for a,b in zip(files[0],files[1]))==66
    assert sum(a!=b for a,b in zip(files[0],files[2]))==55
    return len(old),len(rows),1 << 14,len(files[0]),[sha256(data).hexdigest()[:16] for data in files]


def eight_signed_stream():
    q = SHEETS**3
    hits = [bytearray(q*q) for _ in range(3)]
    cols = [sum(1 << w for w in range(8) if w >> j & 1) for j in range(3)]
    rough = [[int((j*47 + t*29 + j//31) % (17+t) < (8+t//2)) for j in range(3*q)] for t in range(3)]
    coarse = [descend_word(bits,3) for bits in rough]
    rough_fails = [0]*len(rough)
    weights = Counter()
    digest = sha256()
    record = Struct('<QB')
    original_scopes = {(1,2,3)}
    owner_tests = 0
    for jrow,(owner,row) in enumerate(eight_corners((1,2,3))):
        a,b,c = (abs(v)-1 for v in row)
        b -= q
        c -= 2*q
        for table,addr in zip(hits,(a*q+b,a*q+c,b*q+c)):
            assert not table[addr]
            table[addr] = 1
        true_bits = 0
        for j,v in enumerate(row):
            true_bits |= cols[j] if v>0 else cols[j]^255
        assert true_bits^255 == 1 << owner
        for t,(bits,p) in enumerate(zip(rough,coarse)):
            if owner==p and all(bits[abs(v)-1] == (v<0) for v in row):
                rough_fails[t] += 1
        coord = permission_index(3*q,row)
        old_coord = permission_index(3,sign_row((1,2,3),owner))
        if jrow % 257 == 0:
            assert permission_owner(3,original_scopes,tuple(reversed(row))) == old_coord
            assert permission_owner(3,original_scopes,(-row[0],row[1],row[2])) is None
            shifted = (abs(row[2])-1) % q
            shift = (abs(row[2])-1)//q*q + (shifted+1)%q + 1
            assert permission_owner(3,original_scopes,(*row[:2],shift if row[2]>0 else -shift)) is None
            owner_tests += 3
        digest.update(record.pack(coord,old_coord))
        weights[owner] += 1
    assert all(all(table) for table in hits) and all(rough_fails)
    assert weights == {p:55**p.bit_count()*66**(3-p.bit_count()) for p in range(8)}
    for permission in range(256):
        assert bool(permission) == any(all(permission >> j & 1 or p!=j for j in weights) for p in range(8))
    for color in range(2):
        assert girth([(x,y+SHEETS,z+2*SHEETS) for x,y,z,g in LOCAL if g==color]) == 6
    assert digest.hexdigest() == 'e02c52b7bbfd7801864a07b9a8f5df268557282fe9b0bd46e0b85631cd779dd6'
    return sum(weights.values()),8*comb(3*q,3),list(sorted(weights.items())),rough_fails,owner_tests,digest.hexdigest()


def packet_covers():
    results = []
    literal_checks = 0
    for d in (1,2,7,8):
        for left,right in product(range(2),repeat=2):
            checks = []
            for j in range(d):
                checks.append(Check((j+1,d+j+1,2*d+j+1),left,None))
                checks.append(Check((j+1,d+(j+1)%d+1,2*d+(j+3)%d+1),right,None))
            grouped = girth([c.names for c in checks])
            rows = [row for c in checks for row in c.clauses()]
            raw = girth([tuple(map(abs,r)) for r in rows])
            word = solve_equations(3*d,checks)
            assert raw==4 and (word is not None)==(left==right or d%2==0)
            if word is not None:
                assert all(row_holds(r,word) for r in rows)
                literal_checks += len(rows)
            if left==0 and right==1:
                results.append((d,grouped,raw,word is not None))
    assert results[-2:]==[(7,12,4,False),(8,12,4,True)]
    return results,literal_checks


def binary_endpoints():
    host = fixture(0).split_occurrences()
    sizes = [sum((55**p.bit_count())*(66**(3-p.bit_count())) for p in range(8) if p.bit_count()%2!=rhs)
             for rhs in range(2)]
    assert sizes==[885115,886446]
    ends = []
    for mask in (496,504):
        old = host.required_rows(mask)
        _,eqs = read_packets(host.names,[permission_index(host.names,row) for row in old])
        word,_=certificate(eqs)
        active=host.active(mask)
        projected=sum(sizes[c.parity] for c in active)
        if word is not None:
            assert all(row_holds(row,word) for row in old)
        ends.append((mask,word is not None,len(old),projected))
    assert not ends[0][1] and ends[1][1] and ends[0][-1]-ends[1][-1]==885115
    return host.names, SHEETS**3*host.names, 8*comb(SHEETS**3*host.names,3),ends


if __name__ == '__main__':
    print('majority boxes per color, translation representatives, minima:',rectangle_minima(),flush=True)
    print('full signed Fano permission cube:',fano_permissions(),flush=True)
    print('odd/even packet covers:',packet_covers(),flush=True)
    print('binary rank permission endpoints:',binary_endpoints(),flush=True)
    print('three-split ordinary rows and coordinate digest:',eight_signed_stream(),flush=True)
