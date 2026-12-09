"""Check all conditional marginals, strict boundary words, and the earlier transported samplers."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost
from check_shared_first_sites_on_numbered_parallel_sat_cells import conserved,raw_input
from check_signed_sections_on_identical_shared_bank_sat_addresses import signed_pair,changed_incoming
from finite_packing_of_shared_bank_sat_words import budget
from packing_distinct_signed_bank_marginals_on_sat_cells import (
    MixedSignedBankWords,complete_mixed_law,typed_packing,verify_mixed,
)
from shared_first_sites_on_three_parallel_sat_cells import conditional_shells
from transporting_the_aligned_sat_bank_sampler_between_signed_sections import (
    draw_transported,independent_probability,private_sizes,translated_kernel,transported_probability,
)


EXPECTED = {
    (3,0):Fraction(581185227,1073741824),
    (3,1):Fraction(577896669,1073741824),
    (6,0):Fraction(1509095755,2147483648),
    (6,1):Fraction(784222737,1073741824),
}


def verify_conditional_law(rows,sizes,packing):
    law = complete_mixed_law(rows,sizes,packing)
    actual = [[Fraction() for _ in row] for row in rows]
    passing = Fraction()
    for t,w in law.items():
        for c,m in Counter(t).items():
            kind,z = divmod(c,16)
            actual[kind][z] += w*m/sizes[kind]
        if sum(c%16 for c in t)<=budget(sum(sizes)):
            passing += w
    assert tuple(map(tuple,actual))==rows and passing==packing[0]
    return len(law)


def check_transport_kernels(read):
    for key in read.common_counts:
        a=key[0]
        for actual_a,(delta,p),true_row in zip(key,read.types,read.counts(key),strict=True):
            for base in (0,1):
                observed = [Fraction() for _ in range(16)]
                for z in range(16):
                    weights=private_sizes(a,z,base)
                    if not weights:
                        continue
                    kernel=translated_kernel(a,z,base,actual_a,(delta.bit_count()+p+base)%2)
                    denom=sum(y for _,y in kernel)
                    for t,w in kernel:
                        observed[t] += Fraction(w*sum(weights.values()),denom)
                assert tuple(observed)==true_row


def boundary_paths(read):
    """Reach the closest passing and failing optimized sums at any supported common pattern."""
    n=len(read.cells)
    cap=budget(n)
    extrema = {}
    for a in range(16):
        shared=(1<<a)-1
        key=tuple((shared^d).bit_count() for d,_ in read.types)
        rows=read.counts(key)
        by_cell=[None]*n
        for members,row in zip(read.members,rows,strict=True):
            for i in members:
                by_cell[i]=[z for z,w in enumerate(row) if w]
        paths = {0:()}
        for support in by_cell:
            new = {}
            for s,prefix in paths.items():
                for z in support:
                    if s+z not in new:
                        new[s+z]=prefix+(z,)
            paths=new
        for s,path in paths.items():
            good=s<=cap
            if good not in extrema or (good and s>extrema[good][0]) or (not good and s<extrema[good][0]):
                extrema[good]=s,shared,path
    return extrema


def numerical_crosscheck():
    for p in (0,1):
        for n,r in ((3,1),(6,3)):
            rows=(conditional_shells(15,0,7,0,0),conditional_shells(15,0,8,0,p))
            sizes=n-r,r
            active=[[16*k+z for z,w in enumerate(row) if w] for k,(row,size) in enumerate(zip(rows,sizes,strict=True)) for _ in range(size)]
            num=typed_packing(rows,sizes)
            exact=typed_packing(rows,sizes,True)
            assert num[0]==exact[0]
            cheapest=min(sum(exact[1][z] for z in t) for t in product(*active) if sum(z%16 for z in t)<=budget(n))
            assert cheapest>=1
            for prices,used in [((0,)*32,exact[2]),(exact[1],{})]:
                try:
                    verify_mixed(rows,sizes,prices,used)
                except ValueError:
                    continue
                raise AssertionError("accepted a broken typed packing")
    print("four exact independent linear-rational prices and explicit typed path enumerations",flush=True)


def physical(n,r,decorated):
    aligned,raw=signed_pair(n,r,decorated)
    _,input_word=raw_input(aligned,0,n)
    results=[]
    for adjusted,x in enumerate((input_word,changed_incoming(input_word,n,r))):
        read=MixedSignedBankWords(raw.printed,range(11*n),x)
        assert read.types==((0,0),(32767,1-adjusted)) and read.sizes==(n-r,r)
        assert sum(read.common_counts.values())==2**15
        count_atoms=0
        for key,m in read.common_counts.items():
            assert m==comb(15,key[0]) and key[1]==15-key[0]
            rows=read.counts(key)
            count_atoms+=verify_conditional_law(rows,read.sizes,typed_packing(rows,read.sizes))
        check_transport_kernels(read)
        exact=read.best_probability()
        assert exact==EXPECTED[n,adjusted] and (3*exact>=2)==(n==6)
        iid=independent_probability(read)
        old=[transported_probability(read,p) for p in (0,1)]
        assert max(iid,*old) < Fraction(2,3)
        rng=Random(505321)
        supports={}
        for a in range(16):
            shared=(1<<a)-1
            for t,w in read.conditional_law(shared).items():
                good=sum(z%16 for z in t)<=budget(n)
                if w and good not in supports:
                    score,word=read.lift(shared,t,rng)
                    conserved(read,word)
                    assert cost(raw,word)==score and (16*score<495*n)==good
                    supports[good]=score
        assert len(supports)==2
        near=[]
        for good,(s,shared,t) in sorted(boundary_paths(read).items(),reverse=True):
            score,word=read.fill(shared,t,rng)
            conserved(read,word)
            assert score==cost(raw,word)==5*s and (16*score<495*n)==good
            near.append(score)
        if n==6:
            assert near==[185,195 if adjusted else 190]
        draws=[]
        for make in (read.draw,read.independent_draw,lambda rng:draw_transported(read,0,rng),
                     lambda rng:draw_transported(read,1,rng)):
            group=[]
            for _ in range(3):
                score,word=make(rng)
                conserved(read,word)
                assert cost(raw,word)==score
                group.append(score)
            draws.append(group)
        results.append((adjusted,exact,iid,old,count_atoms,supports,near,draws))
    print("native words on changed signed sections",n,r,decorated,len(raw.printed),checksum(raw.printed),
          [(adj,v,[float(x) for x in [i,*old]],c,s,b,d) for adj,v,i,old,c,s,b,d in results],flush=True)
    return results


if __name__=="__main__":
    numerical_crosscheck()
    for n,r in ((3,1),(6,3)):
        assert physical(n,r,False)==physical(n,r,True)
