"""Price the readable mask, damaged numerical representatives and proper-clause prior."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS, PERFECT, weighted_min
from mask_only_estimates_for_sparse_physical_checks import (
    blind_success, digit_intervals, mask_mode, modal_residue, native_counts,
    pack_mask, pinned_success, predict_received, printer_width, read_mask, tag_rows,
)
from three_gibbs_levels_on_adjacent_sat_restrictions import (
    ACCURACY, CHILD_SHARE, EDIT_RADIUS, GAP, MAX_DECORATED_ROWS_PER_OLD, combine_gap_sources, energy_interval,
)


def finite_words():
    checks = 0
    for d in range(8):
        words = list(product((0,1),repeat=d))
        hits = Counter()
        for signs in product((1,2),repeat=d):
            law = Counter(sum(a*b for a,b in zip(signs,x))%3 for x in words)
            chosen = modal_residue(d,signs.count(2),0)
            assert F(law[chosen],1<<d)==blind_success(d)
            for x in words:
                hits[x] += sum(a*b for a,b in zip(signs,x))%3==chosen
                checks += 1
        assert all(F(v,1<<d)==blind_success(d) for v in hits.values()) and len(hits)==len(words)
    for n in range(1,32):
        avg = sum(comb(n,d)*F(2,3)**d*F(1,3)**(n-d)*blind_success(d) for d in range(n+1))
        assert avg == F(1,3)+F(1,2)*F(2,3)**n
    return checks,31


def proper_priors():
    # Two switches of each signed triple give nonuniform true literals in the coordinate convention.
    bits = list(product((0,1),repeat=6))
    prior = [x for x in bits if sum((1-x[0],x[1],x[2])) in (1,2)
             and sum((x[3],1-x[4],1-x[5])) in (1,2)]
    assert len(prior)==36
    cases=0
    for S in range(64):
        sites=[i for i in range(6) if S>>i&1]
        total=0
        for r in product((1,2),repeat=len(sites)):
            law=Counter(sum(a*x[i] for a,i in zip(r,sites))%3 for x in prior)
            best = modal_residue(len(sites),r.count(2),0)
            assert law[best]==max(law.values())
            total+=law[best]
            cases+=1
        assert F(total,len(prior)*2**len(sites))==blind_success(len(sites))
    # Three actual old pins. A measured hit of two is enough to improve every even d >= 2.
    gains = []
    for n in range(4,14):
        for d in range(1,n+1):
            improved = pinned_success(n,d,3)
            if d>1:
                assert improved-blind_success(d) >= F(d*(d-1),n*(n-1)*(1<<d))
            else:
                assert improved-blind_success(d) == F(3,2*n)
            gains.append(improved-blind_success(d))
    return cases,len(gains),min(gains)


def arithmetic():
    lo = {}
    hi = {}
    for share in (F(0),CHILD_SHARE,F(1)):
        lo[share] = 2*share*GAP*F(256,257)
        hi[share] = share/4+2*(1+share/6)/369+F(1,1<<65)
        assert hi[share]-lo[share]<F(1,125)
    assert min(lo[CHILD_SHARE]-hi[F(0)],lo[F(1)]-hi[CHILD_SHARE])>F(1,20)
    lower_density = 16*19*2276
    upper_density = MAX_DECORATED_ROWS_PER_OLD
    assert F(1,125*lower_density)+(F(1,250)+F(131,8))*EDIT_RADIUS<2*ACCURACY
    assert (1-upper_density*EDIT_RADIUS/2)/20-F(131,8)*upper_density*EDIT_RADIUS>ACCURACY*upper_density
    return [float(hi[s]-lo[s]) for s in lo],float(lo[F(1)]-hi[CHILD_SHARE])


def headers():
    checks=0
    for r in product((0,1,2),repeat=5):
        for b,k in product(range(3),range(4)):
            tag=pack_mask(r,b,k)
            residual=r[k:]
            assert mask_mode(tag,k)==modal_residue(sum(v!=0 for v in residual),residual.count(2),b)
            checks+=1
    return checks


def native():
    scans = literal = predictions = extrema = 0
    for symbol,(b,c) in enumerate(((PERFECT,PERFECT),(PERFECT,CORNERS),(CORNERS,CORNERS))):
        layout=combine_gap_sources(b,c)
        oldmin=weighted_min(layout.weighted)
        for dec in (False,True):
            native=layout.printing(dec)
            selected=(1,2,1)
            low,high=energy_interval(layout,oldmin,dec)
            for target in range(3):
                n,read=tag_rows(native,pack_mask(selected,target))
                width=printer_width(n,read)
                assert width==native.block_size
                counts=native_counts(n,read,width)
                assert counts==(layout.gates,layout.gates-2*layout.old_rows)
                scans+=2*len(range(0,native.groups-121,124))
                for g in range(6):
                    at=g*width+2
                    assert sorted(native.row(at))==sorted(read(at))
                    literal+=1
                value=predict_received(n,read)
                assert layout.symbol(value,dec)==target
                for m in (low,high):
                    assert (abs(value-m)<ACCURACY) == (target==symbol)
                    extrema+=1
                predictions+=1
    return scans,literal,predictions,extrema


def edited():
    rng=Random(74331)
    layout=combine_gap_sources(PERFECT*8,CORNERS*8)
    counts=[]
    for dec in (False,True):
        native=layout.printing(dec)
        width=native.block_size
        tag=pack_mask((2,1,0,1,1),0,3)
        n,clean=tag_rows(native,tag,3)
        d=n>>32
        assert d in (2,3)
        for mode in ('type','tag','gates','inverters'):
            changes = {}
            if mode=='type':
                for j in range(d):
                    at=475*j+5
                    a,b,c=clean(at)
                    changes[at]=a,b,-c
            elif mode=='tag':
                for j in range(d):
                    at=(2*d+1+j)*width+2
                    a,b,c=clean(at)
                    changes[at]=b,a,c
            else:
                for g in rng.sample(range(layout.gates),d):
                    at=(16*(124*g+(121 if mode=='gates' else 120))+(0 if mode=='gates' else 4))*width
                    a,b,c=clean(at)
                    changes[at]=(native.sites+10, -native.sites-11, -c)
            def read(j):
                return changes[j] if j in changes else clean(j)
            assert printer_width(n,read)==width and read_mask(n,read,width,3)==tag
            g,p=native_counts(n,read,width)
            assert abs(g-layout.gates)+abs(p-(layout.gates-2*layout.old_rows))<=d
            if mode=='gates':
                assert g==layout.gates-d
            iv=digit_intervals(n,g,p)
            v=weighted_min(layout.weighted)
            received_low=F(4*layout.gates+2*v-d,n)
            received_high=F(4*layout.gates+2*v+7*d,n)+2*(layout.old_rows+F(4*v,3))/(369*n)+F(layout.old_rows,n<<65)
            for i,(lo,hi) in enumerate(iv):
                mid=(lo+hi)/2
                for x in (received_low,received_high):
                    assert (abs(mid-x)<ACCURACY) == (i==1)
            counts.append((n,d,mode))
    return counts


if __name__=='__main__':
    print('All hidden words, signed masks and dense averages',finite_words())
    print('Signed read-once prior and pinned gains',proper_priors())
    print('Intrinsic numerical widths and minimum adjacent separation',arithmetic())
    print('Public headers and residual pin modes',headers())
    print('Literal calibration probes, legal row permutations, numerical reports and extrema',native())
    print('Actual substituted lists, counts and affected measurements',edited())
