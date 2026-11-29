"""Signed-distance slopes, transport capacities, moderate exponents and printed outputs."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_paired_cutoff_transports_on_the_fano_cycle import (
    conditional_pairs, cost_coefficient, scaled, uniform_tilts)
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from finite_edit_costs_on_the_thermal_fano_cycle import RATIO_ENDPOINTS, THIRDS
from growing_cutoff_transports_on_the_fano_cycle import (
    EPS, GOOD, PADDING, UNITS, WITNESSES, DyadicFanoTransport, edit_count,
    join_strength, preferred_pair_floors, signed_right_atoms)
from near_optimal_binary_words_on_signed_sources import stitch_copies
from signed_distance_of_the_thermal_fano_words import cutoff_sets, distances
from stitched_fano_source_transfer import fano_source
from thermal_distance_on_the_stitched_fano_cycle import (
    Bounds, Perron, Scaled, constant, dot, normalise, reports, sum_matrix)


def cutoff_slopes():
    scopes,_ = fano_source()
    d = distances(GOOD)
    zm = [x.bit_count()<=d[x] for x in range(128)]
    tight = Counter()
    cutoffs = cutoff_sets(scopes)
    for offset in (F(-1,4),F(1,4)):
        w = [min(d[x],x.bit_count()-F(2,3)+offset) for x in range(128)]
        assert all(w[x]==F(THIRDS[x],3)+offset*zm[x] for x in range(128))
        assert all(abs(w[x]-w[x^(1<<i)])<=1 for x,i in product(range(128),range(7)))
    for mask,n in cutoffs:
        words = [x for x in range(128) if mask>>x&1]
        mean = F(sum(THIRDS[x] for x in words),3*n)
        assert mean>=F(21,16)
        if mean==F(21,16):
            var = F(sum(THIRDS[x]**2 for x in words),9*n)-mean**2
            p = F(sum(zm[x] for x in words),n)
            tight[var,p] += 1
            assert var+F(10,27)*p==F(135,256)
    assert tight=={(F(135,256),0):84,(F(325,768),F(9,32)):357}
    return len(cutoffs),sum(zm),sum(tight.values())


def thermal_gain(decorated):
    zero = reports(decorated)["zero_density"]
    a = F(135,256)
    gain = Scaled(zero.value*constant(F(20,27)/(2*a)**2),zero.shift)
    bound = gain.log_grid()
    assert bound[0] >= -256*(34779 if decorated else 31098)
    return bound


def right_atoms(sampler,decorated):
    h = sampler.target.h
    floors = preferred_pair_floors(h,decorated)
    signed = signed_right_atoms(h,decorated)
    balanced = Counter()
    for (b,l,z,u,v),n in signed.items():
        assert abs(n)<=floors[b,l,z,u,v] and l in GOOD and z in GOOD
        assert 3*edit_count((u,v),(l,z))==THIRDS[u]+THIRDS[v]
        balanced[b,(l>>2)&1,u,v] += n
    assert not any(balanced.values())
    seam,source,lo,hi = WITNESSES[decorated]
    assert (lo[0]>>2)&1 == (hi[0]>>2)&1
    assert sampler.witness_mass>F(1,200000)
    assert all(floors[seam,*y,*source]>=sampler.witness_mass*UNITS for y in (lo,hi))
    ratios = tuple(F(k,1000) for k in RATIO_ENDPOINTS[decorated])
    table = dict(zip(product(range(2),GOOD,GOOD),conditional_pairs(h,decorated,ratios),strict=True))
    gap = table[seam,*hi][3].lo-table[seam,*lo][3].hi
    assert gap > F(11,100)
    for i,anchor in product((4,8,10),range(2)):
        for y in (lo,hi):
            lower,upper = sampler.pair_atom(i,anchor,seam,*y,*source,144)
            assert sampler.witness_mass<=lower<=upper
    for half in (4,8,16,32,64,128):
        assert join_strength(half)*(3*half)**2 < gap
    return len(signed),len(balanced),float(gap)


def four_coefficient(family,decorated):
    matrix,_ = normalise(sum_matrix(family,family.bounds(144),[1]*128),112)
    perron = Perron(matrix,112)
    ratio = perron.left[1]/perron.left[0]
    pi = [perron.left[b]*perron.right[b]/dot(perron.left,perron.right) for b in range(2)]
    rows = {}
    mean_variance = [constant(0),constant(0)]
    second_variance = mean_variance.copy()
    keys = product(range(2),GOOD,GOOD)
    pairs = conditional_pairs(family.h,decorated,(ratio.lo,ratio.hi))
    for (b,l,z),(_,p,_,mean,_,law) in zip(keys,pairs,strict=True):
        second = sum((scaled(j*j,x) for j,x in enumerate(law)),constant(0))
        var = Bounds(max(0,second.lo-mean.hi**2),second.hi-mean.lo**2)
        rows[b,l,z] = p,mean
        mean_variance[b] += p*var
        second_variance[b] += p*var*var
    for table in (mean_variance,second_variance):
        for b in range(2):
            table[b] = Bounds(table[b].lo,table[b].hi+F(1,1<<60))
    signed = Counter()
    for (b,l,z,_,_),n in signed_right_atoms(family.h,decorated).items():
        signed[b,l,z] += n
    delta = constant(0)
    for (b,l,z),n in signed.items():
        if n:
            c = (l>>2)&1
            k = F(n,UNITS)
            p,H = rows[b,l,z]
            delta += scaled(-EPS*k/2,pi[b]*mean_variance[c]*H)
            delta += scaled(EPS**2*k*k/4,pi[b]*second_variance[c]/p)
    base,_ = cost_coefficient(family,decorated)
    value = Bounds(1/(1/base.lo-4*delta.lo),1/(1/base.hi-4*delta.hi))
    floor = F(95684751 if decorated else 96605428,10**8)
    assert floor<value.lo<=value.hi<floor+F(3,10**8) and value.hi<base.lo
    return float(value.lo),float(value.hi),float(delta.lo),float(delta.hi)


class RationalBits:
    """Binary prefix inside a certified interval on either side of a posterior coin."""

    def __init__(self,value):
        self.remainder = value

    def getrandbits(self,width):
        self.remainder *= 1<<width
        result = int(self.remainder)
        self.remainder -= result
        return result


def witness_coins(sampler):
    b,source,lo,hi = sampler.witness
    checked = 0
    for anchor,terminal,half,sign in product(range(2),(lo,hi),(4,8,32),(-1,1)):
        i = 4+2*half-2
        low,high = sampler.pair_atom(i,anchor,b,*terminal,*source,176)
        strength = join_strength(half)
        change = (1 if terminal==hi else -1)*strength*sign*sampler.witness_mass
        envelope = 1+3*half*strength
        endpoints = [(1-change/mass)/envelope for mass in (low,high)]
        for point,expected in ((min(endpoints)-F(1,1<<60),True),
                               (max(endpoints)+F(1,1<<60),False)):
            assert 0<point<1
            assert sampler.accept_change(i,anchor,b,terminal,source,change,envelope,
                                         RationalBits(point))==expected
            checked += 1
    return checked


def scored_sources(decorated):
    checks = [0,0]
    prefixes = 0
    for size,m in ((2,2),(4,8),(8,18),(16,36),(32,46)):
        sampler = DyadicFanoTransport(m,decorated,size)
        for cap in (0,m,2*m,7*m):
            seed = 4139+m+cap
            candidate,target = sampler.coupled_blocks(Random(seed))
            cost = edit_count(candidate,target)
            output = sampler.sample_blocks(cap,Random(seed))
            assert output==(target if cost<=cap else candidate)
            assert edit_count(candidate,output)<=cap
            checks[cost<=cap] += 1
        if size>=8:
            b,_,low,high = sampler.witness
            for anchor,terminal in product(range(2),(low,high)):
                right = (PADDING,)*(size//2-2)+terminal
                left = tuple(GOOD[j%len(GOOD)] for j in range(size//2))
                y = left+right
                x = sampler.chunk_candidate(4,anchor,b,y,Random(47209+size+anchor))
                assert x[size//2:-2]==right[:-2]
                assert 3*edit_count(x,y)==sum(THIRDS[j]-THIRDS[k] for j,k in zip(x,y))
                prefixes += 1
    assert all(checks)
    return *checks,prefixes


def registered_draw(decorated):
    m = 8
    sampler = DyadicFanoTransport(m,decorated,4)
    cap = 0 if decorated else 7*m
    seed = 53574+decorated
    candidate,target = sampler.coupled_blocks(Random(seed))
    raw = target if edit_count(candidate,target)<=cap else candidate
    full = sampler.sample_full(cap,Random(seed))
    rows = stitch_copies(sampler.target.base*1024,m)
    root = 7*m+1
    width = 13 if decorated else 10
    assert len(full)==root+width*len(rows)
    assert all(v in (0,1) for v in full.values())
    assert raw==[sum(full[7*i+j+1]<<j for j in range(7)) for i in range(m)]
    masks = literal_masks(print_native([(1,2,3)],decorated)[2][0])
    table = [loss(masks,w) for w in range(1<<(width+4))]
    printed = source_loss = 0
    for j,row in enumerate(rows):
        truth = sum((full[abs(v)]^(v<0))<<i for i,v in enumerate(row))
        word = truth|(full[root]<<3)
        start = root+width*j+1
        for i in range(width):
            word |= full[start+i]<<(4+i)
        printed += table[word]
        source_loss += truth==0
    assert printed>=source_loss
    return len(full),len(rows)*len(masks),edit_count(candidate,raw),source_loss,printed


def main():
    parser = ArgumentParser()
    parser.add_argument("--registered-full",action="store_true",help="score every row on both full native draws")
    args = parser.parse_args()
    print("Cutoffs, signed corner words and tight cutoffs",cutoff_slopes(),flush=True)
    for decorated in (False,True):
        sampler = DyadicFanoTransport(72,decorated)
        print("Printer",decorated,"256 log2 thermal gain",thermal_gain(decorated),flush=True)
        print("Right atoms, balanced candidate groups and padding witness gap",
              right_atoms(sampler,decorated),flush=True)
        print("Exact posterior decisions at both sides of the signed rare-word coins",
              witness_coins(sampler),flush=True)
        print("Full four-block coefficient and change in between-target variance",
              four_coefficient(sampler.target,decorated),flush=True)
        intervals,(small,large,variance) = uniform_tilts(sampler.target,decorated)
        assert small>2.50 and large<2.81 and variance>.672
        print("Certified tilted intervals, mean range and minimum variance",
              intervals,small,large,variance,flush=True)
        print("Hard-cap fallback, deliveries and padded conditional draws",scored_sources(decorated),flush=True)
        if args.registered_full:
            print("Named bits, printed rows, reported edits, source and native losses",
                  registered_draw(decorated),flush=True)


if __name__=="__main__":
    main()
