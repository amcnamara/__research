"""Check both Gram estimates, corrupted literal words, native lifts and the zero-signal control."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from unittest.mock import patch

import networkx as nx
import numpy as np
from sympy import Matrix, eye, sqrt

from affine_product_side_search import solve_rows
from balanced_pivot_degree_reduction import common_price
from check_repairing_exterior_cuts_by_literal_votes import euler_orient
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from global_exterior_cuts_on_balanced_pivot_rows import GroupedCycleLift
from periodic_words_on_a_frustrated_exterior import (
    ExteriorInput, label_by_anchors, polygon, read_periodic_print, read_periodic_word,
)
from rational_grams_for_periodic_exterior_words import clip_diagonal, correlation_gram, inner, linear_step
from repairing_exterior_cuts_by_literal_votes import repair_from_clauses
from source_ground_certificates import is_psd
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def exact_bounds():
    lo,hi = F(333,106*30),F(355,113*30)
    assert (lo**2/2-hi**4/24)/960 > F(1,176000)
    assert 2*lo**2-hi**2/2-(2*hi)**4/24>F(1,62)
    assert lo/2-(hi/2)**3/6 > F(52,1000)
    budget = F(1,50_000_000)
    upper = (176000+6400*62)*(8*budget+F(1,10**10))+budget
    assert upper < F(92,1000) < F(3,32)
    d = 30_720_000
    assert 1+F(6*(d+30),d-30)<8
    # Discrete fourth moment independently on eight directions, with exact radicals.
    quad = (1,0), (sqrt(2)/2,sqrt(2)/2), (0,1), (-sqrt(2)/2,sqrt(2)/2)
    checked = 0
    for a,b,c in product(range(-3,4),repeat=3):
        mean = sum((a*x*x+2*b*x*y+c*y*y)**2 for x,y in quad)/4
        expected = F((a+c)**2+2*(a*a+2*b*b+c*c),8)
        assert (mean-expected).expand()==0
        checked += 1
    return float(upper),checked


def gram_controls():
    # Enumerating all pairs gives an independent exact test of the rational clipping bound.
    clipped = 0
    for x,y,z,w in product(range(-3,4),repeat=4):
        frame = Matrix([[x,y],[z,w]])/2
        point = frame*frame.T
        gram = clip_diagonal(point)
        assert gram[0,0]==gram[1,1]==1 and abs(gram[0,1])<=1
        excess = sum(max(0,point[i,i]-1) for i in (0,1))
        assert abs(point[0,1]-gram[0,1])<=excess
        clipped += 1
    spectra = 0
    for n in range(2,8):
        for sign in (-1,1):
            h = sign*(Matrix.ones(n)-eye(n))
            g = correlation_gram(h,F(1,10**6))
            optimum = n if sign==-1 else n*(n-1)
            assert is_psd(g.tolist()) and g.diagonal()==Matrix.ones(1,n)
            assert optimum-F(1,10**6)<=inner(h,g)<=optimum
            spectra += 1
    for i in range(-4,5):
        h = Matrix([[F(i,10),F(1,3)],[F(1,3),-F(i,10)]])
        ray = linear_step(h,F(1,1000))
        value = inner(h,ray)/2
        assert ray.rank()==1 and ray.trace()==2
        assert is_psd(((value+F(1,1000))*eye(2)-h).tolist())
        spectra += 1
    with patch("rational_grams_for_periodic_exterior_words.spectral_certificate",return_value=None):
        h = Matrix([[0,-2],[-2,0]])
        g = correlation_gram(h,F(1,100))
        assert inner(h,g)>=4-F(1,100)
        spectra += 1
    with patch("numpy.linalg.eigh",side_effect=np.linalg.LinAlgError()):
        for off in (F(1,3),F(-1,2)):
            h = Matrix([[F(1,4),off],[off,-F(1,4)]])
            ray = linear_step(h,F(1,200))
            assert is_psd(((inner(h,ray)/2+F(1,200))*eye(2)-h).tolist())
            spectra += 1
    return clipped,spectra


def phase_controls():
    points = Matrix(polygon())
    ideal = points*points.T
    offsets = 0
    for root in range(60):
        for delta in (15,-15):
            labels = label_by_anchors(ideal,root,(root+delta)%60)
            assert labels==[((i-root)*(1 if delta>0 else -1))%60 for i in range(60)]
            offsets += len(labels)
    rr = np.asarray(points.tolist(),dtype=float)
    rr /= np.linalg.norm(rr,axis=1)[:,None]
    cos = rr@rr.T
    p = rr@np.linalg.inv(rr.T@rr)@rr.T
    rng = np.random.default_rng(53)
    checked = 0
    for size in (1,2,3,5,13,30):
        for _ in range(12):
            frame = np.c_[rr,np.zeros((60,3))]
            bad = rng.choice(60,size,replace=False)
            frame[bad] = rng.normal(size=(size,5))
            frame /= np.linalg.norm(frame,axis=1)[:,None]
            g = frame@frame.T
            lost = np.trace((np.eye(60)-p)@g)/60
            assert np.mean((g-cos)**2) <= 8*lost+1e-12
            checked += g.size
    return offsets,checked


def streamed_native_cost(rows,word,decorated):
    # Evaluate each individual printed clause on the named output. Global anchors agree at zero.
    _,_,blocks = print_native([(1,2,3)],decorated)
    block = blocks[0]
    local_names = max(abs(x) for r in block for x in r)
    frames = []
    for source in range(8):
        bits = lift_word([(1,2,3)],source,decorated,0,False)
        frames.append([(bits>>(i-1))&1 for i in range(1,local_names+1)])
    codes = np.fromiter((sum((word[abs(x)]^(x<0))<<j for j,x in enumerate(r)) for r in rows),
                        dtype=np.int8,count=len(rows))
    actual = np.asarray(frames,dtype=np.int8)[codes]
    total = 0
    for r in block:
        failed = np.logical_and.reduce([actual[:,abs(x)-1]==int(x<0) for x in r])
        total += np.count_nonzero(failed)
    return len(rows)*len(block),int(total)


def literal_cases(rng):
    lift = GroupedCycleLift(256,1)
    swaps = [(p,3) for p in range(1,lift.pivots+1,127)]
    rows,plant = lift.signing("weak",rng,swaps)
    hostile,restored = euler_orient(rows,plant)
    assert repair_from_clauses(hostile)[0]==28770
    # Twelve full forbidden-corner tables force exactly twelve losses, all on the same scope.
    fresh = tuple(max(plant)+j for j in (1,2,3))
    changed = hostile.copy()
    for i in range(96):
        changed[i] = tuple((-v if (i>>j)&1 else v) for j,v in enumerate(fresh))
    reports = []
    micro = 0
    for index,original in enumerate((rows,hostile,changed)):
        received,_ = transformed(original,rng)
        result = read_periodic_word(received,seek_perfect=index<2)
        assert result.failures==literal_score(received,result.word)==(12 if index==2 else 0)
        if index:
            for mode in (False,True):
                size,cost = streamed_native_cost(received,result.word,mode)
                assert cost==result.failures
                micro += size
        reports.append((result.failures,result.candidates))
    small = GroupedCycleLift(2,1)
    original,_ = small.signing("failing",rng,[(p,0) for p in range(1,61,3)])
    complete = 0
    for mode in (False,True):
        raw = [r for block in print_native(original,mode)[2] for r in block]
        received,_ = transformed(raw,rng)
        word,info = read_periodic_print(received,seek_perfect=True)
        assert info.failures==literal_score(received,word)==0
        complete += len(received)
    return len(rows),len(restored),reports,micro,complete


def unknown_period_and_roles(rng):
    from periodic_words_on_a_frustrated_exterior import phase_patterns
    lift = GroupedCycleLift(20,1)
    old,_ = lift.signing("failing",rng)
    first = [rng.randrange(2) for _ in range(30)]
    differences = first+[1-bit for bit in first]
    pattern = [0]
    for bit in differences:
        pattern.append(pattern[-1]^bit)
    assert pattern.pop()==0 and tuple(pattern) not in phase_patterns()
    rows = []
    for p,a,b in old:
        i,j = abs(a)-1-lift.pivots,abs(b)-1-lift.pivots
        rhs = 1^pattern[i]^pattern[j]^(a<0)^(b<0)
        rows.append((-abs(p) if rhs else abs(p),a,b))
    assert all(sum(p<0 for p,_,_ in rows[i:i+30])==15 for i in range(0,len(rows),30))
    received,_ = transformed(rows,rng)
    read = read_periodic_word(received,seek_perfect=True)
    assert read.failures==0
    site = lift.pivots+1
    fresh = lift.pivots+61
    changed = []
    touched = 0
    for row in rows:
        if site in map(abs,row) and touched<450:
            row = tuple((fresh if x>0 else -fresh) if abs(x)==site else x for x in row)
            touched += 1
        changed.append(row)
    data = ExteriorInput(changed)
    assert fresh in data.sites and site not in data.sites and touched==450 and len(data.extra)==150
    changed_result = read_periodic_word(changed)
    assert changed_result.failures==literal_score(changed,changed_result.word)<3*len(rows)/32
    # Force the exact anchor readout with two inaccurate hidden coordinates.
    fixture = GroupedCycleLift(2,1)
    raw,_ = fixture.signing("failing",rng)
    angles = list(polygon())
    angles[4] = angles[3]
    embedding = Matrix(angles)
    sign = Matrix([-1 if i==23 else 1 for i in range(60)])
    result = read_periodic_word(raw,grams=(sign*sign.T,clip_diagonal(embedding*embedding.T)))
    assert result.method=="Gram anchor rows" and result.failures==literal_score(raw,result.word)
    assert 32*result.failures<3*len(raw)
    return len(rows),read.candidates,touched,len(data.extra),changed_result.failures,result.failures


def cancellation_control(rng):
    reports = []
    for sheets in (1,2,3,5):
        base = GroupedCycleLift(1,sheets)
        base.slots[0][0] = base.slots[0][0][1:]+base.slots[0][0][:1]
        rows = []
        last = base.pivots+60*sheets
        for star in range(base.stars):
            for sheet in range(sheets):
                p = 1+star*sheets+sheet
                for opposite,pivot in enumerate((p,last+p)):
                    z = rng.randrange(2)
                    for r in range(30):
                        a,b = base.edge(star,sheet,r)
                        n = z^base.sheet_bit(a)^base.sheet_bit(b)^opposite
                        sa = rng.randrange(2)
                        sb = sa^(1-opposite)
                        rows.append((-pivot if n else pivot,-a if sa else a,-b if sb else b))
        data = ExteriorInput(rows)
        assert not np.any(data.signed) and nx.is_connected(nx.from_numpy_array(data.unsigned))
        sites = set(data.sites)
        validate = 0
        for _ in range(4):
            switches = {v:rng.randrange(2) for v in sites}
            seen = [tuple(-x if switches.get(abs(x),0) else x for x in row) for row in rows]
            updated = ExteriorInput(seen)
            assert np.array_equal(updated.unsigned,data.unsigned) and not np.any(updated.signed)
            equations = [(sum(1<<(abs(x)-1) for x in r),1^(sum(x<0 for x in r)%2)) for r in seen]
            solution,_ = solve_rows(equations,last+base.pivots)
            word = {abs(x):(solution>>(abs(x)-1))&1 for r in seen for x in r}
            assert not literal_score(seen,word)
            validate += len(seen)
        reports.append((sheets,len(data.sites),validate))
    assert common_price(15,F(1,4))>F(3,32)
    return reports


def main():
    print("Raw edit budget and exact fourth moments",exact_bounds(),flush=True)
    print("Rational clips and certified spectra",gram_controls(),flush=True)
    print("Root positions and perturbed circle Gram entries",phase_controls(),flush=True)
    print("Weak table, Euler exceptions, optimized costs, streamed and shuffled native rows",
          literal_cases(Random(100029)),flush=True)
    print("Unknown periodic bits, displaced role and damaged anchor coordinates",
          unknown_period_and_roles(Random(4224)),flush=True)
    print("Zero signed operator, sheet counts and all-odd scores",cancellation_control(Random(394)),flush=True)


if __name__ == "__main__":
    main()
