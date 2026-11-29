"""Paired old sheets, frozen microscopic fields, raw magnitudes and physical decision thresholds."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from arithmetic_routing_and_numbered_native_rows import compile_formula
from check_coded_inputs_for_the_physical_gap import proper_loss
from check_equality_of_recoded_physical_measurement_replies import walsh
from check_physical_energy_on_projected_xor_charges import gap_fixture, header_triples, literal_from_group
from check_sat_loss_at_five_row_junctions import print_native
from coded_inputs_for_the_physical_gap import connected_header, gate_count, marker_alternatives, translated_pivot
from physical_energy_on_projected_xor_charges import charge_checks
from physical_gibbs_categories_in_the_endpoint_names import (
    binary_endpoint_probes, conjunction_endpoint, endpoint_readout, fixed_category_cuts, freeze_signs,
    join_categories, parity_evidence, read_endpoint_word, sign_word,
)
from signed_pair_summaries_on_affine_sat import clauses_for
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def xor_options(scope):
    zero = tuple(clauses_for((scope,),0))
    return zero,tuple((-first,left,right) for first,left,right in zero)


def projection(family, choices, count, seed):
    rows = 0
    changed = 0
    for dec in (False,True):
        lookup = family.lookup(dec)
        baseline = lookup.baseline
        for selected in choices:
            actual = family.native(selected,dec)
            assert (actual.anchor,actual.sites,actual.rows) == (baseline.anchor,baseline.sites,baseline.rows)
            assert actual.invert == baseline.invert and actual.removed == baseline.removed
            rng = Random(seed)
            addresses = [rng.randrange(actual.rows) for j in range(count)]
            for packet,options in enumerate(family.packets):
                start = lookup.gate_starts[packet]
                gate = start+sum(v>0 for v in options[0][0])
                for group in (124*start,124*gate+23,124*gate+121):
                    addresses += [16*group*actual.block_size+position for position in range(actual.block_size)]
            for addr in addresses:
                left,right = actual.row(addr),baseline.row(addr)
                assert left == lookup.row(selected.__getitem__,addr)
                differences = [(v,w) for v,w in zip(left,right) if v!=w]
                assert len(differences)<=1
                assert all(v*w>0 and max(abs(v),abs(w))<actual.anchor for v,w in differences)
                rows += 1
                changed += bool(differences)
    return rows,changed


def first_native():
    bank = freeze_signs(connected_header((1,2,3)), (marker_alternatives(1,2,3),), {1},4)
    probes = []
    independent = 0
    for dec in (False,True):
        low,high = (bank.native((b,),dec) for b in (0,1))
        assert low.invert == high.invert and low.removed == high.removed and low.anchor == high.anchor
        start = gate_count(bank.header)
        addr = conjunction_endpoint(low.block_size,start,bank.packets[0][0][0])
        code = endpoint_readout(low,high,addr)
        for bit,printer in enumerate((low,high)):
            i,j,off = code
            assert (abs(printer.row(i)[2]) >> j & 1)^off == bit
            lift = compile_formula(bank.source((bit,)))
            anchor,last,(template,) = print_native(((1,2,3),),dec)
            for k in range(825):
                i = (193469*k+addr)%printer.rows
                assert printer.row(i) == literal_from_group(lift,i,template,last-anchor)
                independent += 1
        traced = 0
        for i in range(124*len(low.invert)):
            (x,p),(y,q) = low.group(i),high.group(i)
            assert p == q
            for j,(u,v) in enumerate(zip(x,y)):
                if u!=v:
                    row = 16*i*low.block_size + j*(5+2*dec)
                    a,b = low.row(row),high.row(row)
                    assert a[:2] == b[:2] and a[2]*b[2]>0 and a[2]!=b[2]
                    traced += 1
        probes.append((low.rows,addr,low.row(addr)[2],high.row(addr)[2],traced))
    return probes,independent


def translated_options():
    header = connected_header(range(1,11))
    options = tuple(tuple((translated_pivot(f,s,2),9 if f&1 else -9,10 if f&2 else -10)
                          for f in range(16)) for s in range(4))
    family = freeze_signs(header,(options,options,marker_alternatives(8,9,10)),range(1,9),11)
    selections = [(0,0,0),(0,1,1),(1,2,0),(2,0,1),(3,1,0),(3,3,1)]
    for choices in family.packets:
        assert all(sign_word(rows)==sign_word(choices[0]) for rows in choices)
    try:
        freeze_signs(connected_header((1,2,3)),(marker_alternatives(1,2,3),),{2},4)
    except ValueError as err:
        assert 'varying position' in str(err)
    else:
        raise AssertionError("a change outside the designated shore escaped validation")
    return projection(family,selections,1300,8813)


def nested():
    small = freeze_signs(xor_options((1,2,3))[0],(xor_options((1,2,3)),),{1},2)
    old_min = []
    for bit,options in enumerate(xor_options((1,2,3))):
        source = small.source((bit,))
        base_min = min(proper_loss(xor_options((1,2,3))[0]+options,x) for x in range(8))
        full_min = min(proper_loss(source,x) for x in range(1<<max(abs(v) for c in source for v in c)))
        assert full_min == 2*base_min == 2*bit
        old_min.append(full_min)
    family,body = join_categories(small,small)
    old_rows = len(family.source((0,0)))
    assert F(body,old_rows) >= F(256,257)
    rng = Random(77901)
    minimum_margin = F(1)
    counts = []
    opposite_pairs = 0
    for dec in (False,True):
        baseline = family.native((0,0),dec)
        probes = binary_endpoint_probes(family,dec)
        certs = []
        first,second = fixed_category_cuts(baseline,old_rows,body)
        for code,choices in enumerate(((0,0),(0,1),(1,1))):
            native = family.native(choices,dec)
            charges = read_endpoint_word(native.row,probes)
            pair = [parity_evidence(((1,2,3),)*2, ((charges>>i)&1)<<1) for i in range(2)]
            assert sum(kind=='contradiction' for kind,word in pair)==code
            for i,(kind,w) in enumerate(pair):
                if kind=='word':
                    assert (7&w).bit_count()%2==0 and choices[i]==0
                else:
                    assert w==3 and choices[i]==1
            certs.append([kind for kind,w in pair])
            assert native.rows == baseline.rows and native.invert == baseline.invert
            assert native.removed == baseline.removed and native.anchor == baseline.anchor
            scores = [0,97,128]
            optimum = F(body*scores[code],128*8)
            assert optimum.denominator==1 and (not optimum or optimum>=F(3*old_rows,32))
            offset,n = 4*len(native.invert),native.rows
            damage = n >> 32
            lower = (offset+2*optimum-damage)/n
            upper = (offset+2*optimum+7*damage+2*(old_rows+4*optimum/3)/369+F(old_rows,1<<65))/n
            category = lambda x:int(x>=first)+int(x>=second)
            for val in (lower-ACCURACY,upper+ACCURACY):
                assert category(val)==code
            if code:
                minimum_margin=min(minimum_margin,lower-(first if code==1 else second))
            if code<2:
                minimum_margin=min(minimum_margin,(first if code==0 else second)-upper)
            for _ in range(900):
                j = rng.randrange(n)
                l,r = baseline.row(j),native.row(j)
                assert sum(x!=y for x,y in zip(l,r))<=1
                assert all(x==y or (x*y>0 and max(abs(x),abs(y))<native.anchor) for x,y in zip(l,r))
            counts.append((dec,code,n,int(optimum),damage))
        for i,j in product(range(3),repeat=2):
            assert any(x!=y for x,y in zip(certs[i],certs[j])) == (i!=j)
            opposite_pairs += i!=j
    return counts,float(minimum_margin),opposite_pairs


def uniform_constants():
    refined = (F(1,8)-F(3,65536))*F(4096,4099)
    required = F(1,8)-F(1,4096)
    assert refined>required
    worst = 16*25*(124*F(7,2)+156*24)
    fractional_damage = worst/(1<<32)
    # Scale by the fixed body size, using m/B at most 257/256.
    bounds = []
    for share in (F(0),F(97,128),F(1)):
        low = 2*share*required - fractional_damage*F(257,256)
        high = share/4 + 2*(F(257,256)+share/6)/369
        high += (7*fractional_damage+F(1,1<<65))*F(257,256)
        bounds.append((low-ACCURACY*worst*F(257,256),high+ACCURACY*worst*F(257,256)))
    assert bounds[0][1]<F(3,32) and bounds[1][0]>F(3,32)*F(257,256)
    assert bounds[1][1]<F(229,1024)<bounds[2][0]
    return float(refined),[(float(lo),float(hi)) for lo,hi in bounds]


def xor_host(header,body):
    switched = {a for a,b,c in header}
    shared = header[0][1]
    return freeze_signs(clauses_for(header,0),tuple(xor_options(edge) for edge in body),switched,shared)


def gap_endpoint_controls():
    h = 7
    header,body,charges,slices = gap_fixture(h)
    family = xor_host(header,body)
    steps = [gate_count(opts[0]) for opts in family.packets]
    masks = charge_checks(header,body)
    assert any((row&charges).bit_count()%2 for row in masks)
    row=(1<<h)-1
    square=h*h
    full=(1<<square)-1
    costs=[]
    for aa,bb in product(range(0,1<<h,2),repeat=2):
        mask = sum(row << (i*h) for i in range(h) if aa>>i&1) ^ ((full//row)*bb)
        wrong = [(v^mask).bit_count() for v in slices]
        costs.append(sum(min(k,square-k) for k in wrong))
    original = min(costs)
    assert original == 132
    report = []
    checks = 0
    for dec in (False,True):
        zero = family.native([0]*len(body),dec)
        one = family.native([1]*len(body),dec)
        far = family.native(tuple(charges>>j&1 for j in range(len(body))),dec)
        assert len({(p.rows,p.anchor,p.sites) for p in (zero,one,far)})==1
        assert zero.invert==one.invert==far.invert and zero.removed==one.removed==far.removed
        recovered = 0
        start = gate_count(family.header)
        for i,opts in enumerate(family.packets):
            at=conjunction_endpoint(zero.block_size,start,opts[0][0])
            j,k,offset=endpoint_readout(zero,one,at)
            recovered |= (((abs(far.row(j)[2])>>k)&1)^offset)<<i
            assert far.row(j) == (one if charges>>i&1 else zero).row(j)
            checks += 1
            start+=steps[i]
        assert recovered==charges
        m,n,base=8*h**3,zero.rows,4*len(zero.invert)
        cut=F(32*base+3*m,32*n)
        assert F(base,n)+F(1,1<<27)<cut-ACCURACY
        assert F(base+4*original,n)>cut+ACCURACY
        report.append((dec,n,m,2*original))
    return len(costs),len(masks),checks,report


def hidden_matrix_prior():
    # A public reader can use the matrix entries but its rule is the same on all hidden words.
    rng = Random(77211)
    verified = 0
    for n,d in ((2,1),(2,2),(3,2),(2,3)):
        h = n+1
        size = 1<<(d*h)
        labels = [rng.randrange(3) for _ in range(size)]
        transforms = [walsh(int(y==j) for y in labels) for j in range(3)]
        total = 0
        for w in range(1<<n,1<<h):
            hit=0
            for x,y in enumerate(labels):
                claim = sum(((x>>(i*h)) & w).bit_count()%2 for i in range(d))%3
                hit+=claim==y
            modal=F(max(Counter(i.bit_count()%3 for i in range(1<<d)).values()),1<<d)
            mass=0
            for s in range(1,1<<d):
                b=sum(w<<(i*h) for i in range(d) if s>>i&1)
                mass+=sum(F(t[b]**2,size**2) for t in transforms)
            assert max(F(hit,size)-F(modal),0)**2<=mass
            total+=mass
            verified+=1
        assert total<=1
    return verified


def certificate_advice():
    n=3
    words=range(1<<n)
    tests=range(1<<(n+1))
    # Every set partition of the hidden words, represented by bit masks for the classes.
    partitions=[()]
    for w in words:
        following=[]
        for parts in partitions:
            following.append(parts+(1<<w,))
            for i,A in enumerate(parts):
                following.append(parts[:i]+(A|(1<<w),)+parts[i+1:])
        partitions=following
    opportunities={}
    for A in range(1,1<<(1<<n)):
        support=[w for w in words if A>>w&1]
        valid=sum(all(((w|(1<<n)) & t).bit_count()%2 for w in support) for t in tests)
        # At a one-row measurement the shift bit must be one as well.
        opportunities[A]=F(len(support)*valid,2*len(words)*len(tests))
    maxima=[F(0)]*(n+1)
    for parts in partitions:
        value=sum((opportunities[A] for A in parts),F(0))
        for bits in range(n+1):
            if len(parts)<=1<<bits:
                maxima[bits]=max(maxima[bits],value)
    assert maxima==[F(1,1<<(n+2-b)) for b in range(n+1)]
    return len(partitions),maxima


def quantum_message_control():
    # Express a two-dimensional real effect as a I + x X + z Z.
    columns,width=4,2
    size=1 << (columns*width)
    effects=[[[F(0)]*size for _ in range(3)] for _ in range(3)]
    def trit(matrix,word):
        return sum(((matrix>>(i*columns)) & word).bit_count()%2 for i in range(width))%3
    for matrix in range(size):
        direction=(F(1),F(0)) if matrix%2 else (F(3,5),F(4,5))
        for bit,guess in enumerate((10,13)):
            y=trit(matrix,guess)
            effects[y][0][matrix]+=F(1,2)
            for j,val in enumerate(direction,1):
                effects[y][j][matrix]+=(1-2*bit)*val/2
    table=[[walsh(v) for v in effect] for effect in effects]
    trace=sum(2*sum(a*a for a in v) for row in table for v in row)/size**2
    assert trace==2
    mass=F(0)
    for w in range(8,16):
        sx,sz=(-1)**(w&1)*F(3,5),(-1)**((w>>1)&1)*F(4,5)
        for subset in (1,2,3):
            B=sum(w<<(j*columns) for j in range(width) if subset>>j&1)
            for a,x,z in table:
                amp=a[B]+sx*x[B]+sz*z[B]
                mass+=amp**2/size**2
                assert amp**2<=2*(a[B]**2+x[B]**2+z[B]**2)
    assert 0<mass<=trace
    # Two shared Bell pairs carry all four bits using two transmitted qubits.
    exact_excess_sum=16*(1-F(3,8))**2
    assert 4<exact_excess_sum<=16
    return size,trace,mass,exact_excess_sum


if __name__=='__main__':
    print('Numbered first markers, differing fiber uses, independent full-row comparisons',first_native())
    print('Folded name alternatives, signed microscopic comparisons and differing rows',translated_options())
    print('Three native categories, literal sizes, old minima, edits and smallest numerical margin',nested())
    print('Refined old gap and uniform edited numerical intervals',uniform_constants())
    print('Free shore minimizations, parity checks, recovered endpoint bits and native gaps',gap_endpoint_controls())
    print('Matrix-dependent witness-blind predictors and disjoint rank-one sectors',hidden_matrix_prior())
    print('All side-information partitions and exact one-sided certificate densities',certificate_advice())
    print('Noncommuting qubit effects, trace budget, witness mass and two-Bell-pair excess',quantum_message_control())
