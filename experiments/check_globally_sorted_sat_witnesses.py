"""Compare actual globally sorted fields, punctured inputs and named satisfying words."""
from itertools import combinations, product
from math import comb
from random import Random

from check_hamming_weight_census_on_distinct_signed_sat_rows import z3_forced_phase
from check_named_clique_witnesses_on_ordinary_edge_permissions import read
from check_shared_negations_on_matching_products import negations, pack
from globally_sorted_sat_witnesses import (
    PrefixMobileClauses, anchor_selector, canonical, ordered_weight_gain, read_prefix_word, reroute,
    saturated_selector, suffix_selector,
)
from hamming_weight_census_on_distinct_signed_sat_rows import (
    DistinctMobileClauses, read_dense_word, saturated_rows,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import read_fields, row_holds, write_fields


def raw_increases(before,after):
    return before != after and before & after == before


def motion_stream(host,reader):
    rows = host.initial()
    p = host.n.bit_length()
    ordered = canonical(rows)
    initial = tuple(ordered)
    raw = write_fields(ordered,p)
    previous_indexed = write_fields(rows,p)
    steps = drops = forced = comparisons = z3_count = 0
    for slot,clause,phase in host.moves():
        rows[slot] = clause
        ordered = canonical(rows)
        new = write_fields(ordered,p)
        indexed = write_fields(rows,p)
        assert raw_increases(previous_indexed,indexed) and (indexed ^ previous_indexed).bit_count()==1
        previous_indexed = indexed
        drops += not raw_increases(raw,new)
        if raw_increases(raw,new):
            assert (raw ^ new).bit_count()==1
        raw = new
        assert len(set(ordered)) == len(rows)
        actual = read_fields(new,len(rows),p)
        assert tuple(ordered)==actual
        if phase is not None:
            forced += 1
            if z3_count<3:
                z3_forced_phase(host.n,actual,phase)
                z3_count += 1
        word = host.extension(phase)
        assert all(row_holds(r,word) for r in actual)
        if steps%17==0:
            witness = reader(host.n,actual,len(host.phases))
            assert witness is not None and all(row_holds(r,witness) for r in actual)
        comparisons += len(rows)
        steps += 1
    return (steps,drops,forced,comparisons,z3_count),initial,tuple(ordered)


def gain_tables():
    maxima = [ordered_weight_gain(b) for b in range(13)]
    for b in range(8):
        size = 1 << b
        previous = [0]*(size+1)
        for a in range(size):
            row = [0]
            for j in range(size):
                best = max(row[-1],previous[j+1])
                if a & j == a:
                    best = max(best,previous[j]+(a ^ j).bit_count())
                row.append(best)
            previous = row
        assert maxima[b]==previous[-1]
    assert maxima[8:]==[256,520,1068,2180,4418]
    return maxima


def canonical_motion():
    old = DistinctMobileClauses(127,6,1,3,4,2048)
    before,first,last = motion_stream(old,read_dense_word)
    old.walks = reroute(old.walks)
    after,afirst,alast = motion_stream(old,read_dense_word)
    assert first==afirst and last==alast and before[:3]==(144,48,108) and after[:3]==(144,0,108)
    blocked = DistinctMobileClauses(511,8,1,3,2)
    try:
        reroute(blocked.walks)
    except ValueError as e:
        assert 'incomparable' in str(e)
        left = sorted(p[0] for p in blocked.walks)
        right = sorted(p[-1] for p in blocked.walks)
        failed = [(a,b) for a,b in zip(left,right) if a & b != a]
        assert len(failed)==12 and (265,375) in failed
    else:
        raise AssertionError("the fixed sorted endpoints already lose a one at dimension eight")
    local = [motion_stream(PrefixMobileClauses(*args),read_prefix_word)[0] for args in
             ((63,5,2,4,420),(127,6,3,5,1024))]
    assert all(t[1]==0 for t in local)
    return before,after,local


def eval_batch(circuit,outputs,cases):
    values = circuit.evaluate(pack([raw for raw,word in cases],circuit.inputs),(1 << len(cases))-1)
    assert all(read(values,outputs,i)==word for i,(raw,word) in enumerate(cases))


def saturation_tests():
    tested=coins=decreases=0
    for n in range(3,8):
        net,out = saturated_selector(n)
        fair,fair_out = saturated_selector(n,random_last=True)
        assert len(negations(net))==1 and len(negations(fair))==0
        cases = []
        for w in range(1 << n):
            rows = canonical(saturated_rows(n,w))
            raw = write_fields(rows,n.bit_length())
            assert all(row_holds(row,w) for row in rows)
            cases.append((raw,w))
        eval_batch(net,out,cases)
        fair_cases = [(raw | coin << net.inputs,(w & ((1 << (n-1))-1)) | coin << (n-1))
                      for raw,w in cases for coin in (0,1)]
        eval_batch(fair,fair_out,fair_cases)
        coins += len(fair_cases)
        for raw,w in cases:
            if w>>(n-1):
                assert raw_increases(raw,cases[w ^ (1 << (n-1))][0])
                decreases+=1
        tested += len(cases)
    return tested,coins,decreases


def puncture_sample(n,r,make,exhaust,seed=67411):
    net,out = make(n,r)
    count = len(negations(net))
    rng = Random(seed)
    trials = 0
    cases = []
    m = 7*comb(n,3)
    words = range(1 << n) if exhaust else [0,(1 << n)-1,*[rng.randrange(1 << n) for _ in range(25)]]
    for w in words:
        rows = canonical(saturated_rows(n,w))
        if exhaust:
            deletions = combinations(range(m),r)
        else:
            deletions = [range(r),range(m-r,m),*[rng.sample(range(m),r) for _ in range(6)]]
        for drop in deletions:
            masked = set(drop)
            got = [row for j,row in enumerate(rows) if j not in masked]
            assert len(got)==m-r and all(row_holds(row,w) for row in got)
            cases.append((write_fields(got,n.bit_length()),w))
            trials += 1
            if len(cases)==128:
                eval_batch(net,out,cases)
                cases.clear()
    if cases:
        eval_batch(net,out,cases)
    return n,r,trials,count,len(net.gates)


def deletion_lower(n,tail,r):
    available=[]
    old=(1 << n)-1
    for row in canonical(saturated_rows(n,old)):
        if sum(abs(v)>n-tail for v in row)<2:
            available.append(row)
    assert 7*comb(n,3)-len(available)==7*(comb(tail,2)*(n-tail)+comb(tail,3))
    assert len(available) >= 7*comb(n,3)-r
    # Keep one entire saturated triple through each variable to prove uniqueness after extra deletions.
    protected = {(1,2,v) for v in range(3,n+1)}
    kinds = [tuple(map(abs,row)) in protected for row in available]
    required = 7*comb(n,3)-r
    reserve = required-sum(kinds)
    assert reserve>=0
    keep=[]
    for fixed in kinds:
        keep.append(fixed or reserve>0)
        if not fixed and reserve>0:
            reserve-=1
    prev=None
    for s in range(tail+1):
        w = old ^ (((1 << s)-1) << (n-tail))
        raw_rows = [row for row in canonical(saturated_rows(n,w))
                    if sum(abs(v)>n-tail for v in row)<2]
        rows = [row for yes,row in zip(keep,raw_rows) if yes]
        assert len(rows)==required and all(row_holds(row,w) for row in rows)
        assert all(sum(tuple(map(abs,row))==scope for row in rows)==7 for scope in protected)
        now=write_fields(rows,n.bit_length())
        assert prev is None or raw_increases(prev,now)
        prev=now
    return n,tail,r,required


if __name__=='__main__':
    print('exact ordered matching gains by cube dimension',gain_tables(),flush=True)
    print('indexed comparator, sorted rerouting, disjoint sorted prefixes',canonical_motion(),flush=True)
    print('full saturation, paid and fair tapes, forced final decreases',saturation_tests(),flush=True)
    for args in ((6,1,anchor_selector,True),(10,2,anchor_selector,False),(15,3,anchor_selector,False),
                 (7,1,suffix_selector,False),(8,2,suffix_selector,False)):
        print('punctured signed lists, NOTs and total gates',puncture_sample(*args),flush=True)
    for n,k,extra in ((9,2,0),(12,3,11),(17,4,43)):
        r=7*(comb(k,2)*(n-k)+comb(k,3))+extra
        print('growing missing-row lower control',deletion_lower(n,k,r),flush=True)
