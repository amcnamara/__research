"""Direct list alignments, deletion stability and a literal finite paid circuit."""
from itertools import combinations, product
from math import comb
from random import Random

from check_globally_sorted_sat_witnesses import eval_batch, raw_increases
from check_shared_negations_on_matching_products import negations
from globally_sorted_sat_witnesses import canonical
from hamming_weight_census_on_distinct_signed_sat_rows import saturated_rows
from omissions_for_comparable_sorted_sat_words import (
    compare_catalogues, encoded_catalogue, growth_circuit, lag_value, rank_interval, row_mark, site_weights,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import row_holds, write_fields


def alignments():
    independent=0
    for source,target in product(range(8),repeat=2):
        _,first=encoded_catalogue(3,source)
        _,second=encoded_catalogue(3,target)
        last=[0]*(len(second)+1)
        for a in first:
            now=[0]
            for j,b in enumerate(second):
                now.append(max(now[-1],last[j+1],last[j]+int((a & b)==a)))
            last=now
        assert compare_catalogues(3,source,target)==len(first)-last[-1]
        independent+=1
    checked=entries=0
    for n in (4,5,6,8,12,16,24):
        w=(1 << n)-1
        for d in range(1,min(n-2,8)+1):
            y=w ^ (((1 << d)-1) << (n-d))
            actual=compare_catalogues(n,w,y,trace=n<=12)
            if n<=12:
                r,first,second=actual
                a,b=(write_fields(rows,n.bit_length()) for rows in (first,second))
                assert raw_increases(a,b)
                assert all(row_holds(row,w) for row in first) and all(row_holds(row,y) for row in second)
                entries+=len(first)+len(second)
            else:
                r=actual
            assert r==(n-d)*comb(d,2)+comb(d,3)
            checked+=1
    return independent,checked,entries


def minimum_simultaneous():
    checks=0
    for n in range(3,7):
        best=[7*comb(n,3)+1]*(n+1)
        for states in product(range(3),repeat=n):
            source=sum(int(t>0)<<j for j,t in enumerate(states))
            target=sum(int(t==2)<<j for j,t in enumerate(states))
            d=(source^target).bit_count()
            if d:
                best[d]=min(best[d],compare_catalogues(n,source,target))
                checks+=1
        assert best[1:]==[(n-d)*comb(d,2)+comb(d,3) for d in range(1,n+1)]
    return checks,best[1:]


def direct_census():
    checked=pairs=0
    largest=0
    for n in range(3,11):
        for word in range(1 << n):
            rows=canonical(saturated_rows(n,word))
            for period in (2,4):
                weights=site_weights(n,period)
                selected=[(a,b) for a,b in zip(rows,rows[period:]) if row_mark(a,period) and row_mark(b,period)]
                inside=sum(a[:2]==b[:2] for a,b in selected)
                expected=sum(w for j,w in enumerate(weights) if word >> j & 1)
                assert expected==inside
                crossing=len(selected)-inside
                cap=(n-2 if n%2 else 0) if period==2 else 24*n
                assert 0<=crossing<=cap
                assert len(selected)==lag_value(rows,period)
                largest=max(largest,crossing)
                checked+=1
                pairs+=len(rows)-period
    return checked,pairs,largest


def local_edits():
    differences=set()
    trials=0
    for pattern in range(1 << 11):
        word=[(pattern>>i)&1 for i in range(11)]
        score=lambda w: sum(a*b for a,b in zip(w,w[2:]))
        for i in range(11):
            difference=score(word[:i]+word[i+1:])-score(word)
            differences.add(difference)
            assert -2<=difference<=1
            trials+=1
    return trials,sorted(differences)


def check_actual_circuits():
    rng=Random(316391)
    reports=[]
    for n,r,step in ((5,2,None),(7,5,None),(8,2,3),(9,10,None)):
        circuit,outputs=growth_circuit(n,r,step)
        _,_,low,high=rank_interval(n,r,step)
        assert 0<len(negations(circuit))<=(high-low).bit_length()
        examples=[]
        words=range(1 << n) if n<=7 else [0,(1<<n)-1,*[rng.randrange(1 << n) for _ in range(26)]]
        total=0
        for word in words:
            catalogue=canonical(saturated_rows(n,word))
            m=len(catalogue)
            for dels in (range(r),range(m-r,m),rng.sample(range(m),r)):
                drop=set(dels)
                rows=[c for j,c in enumerate(catalogue) if j not in drop]
                assert all(row_holds(c,word) for c in rows)
                height,weights,lower,upper=rank_interval(n,r,step)
                value=lag_value(rows)+sum(w for i,w in enumerate(weights) if not(word >> i & 1))
                assert lower<=value//height<=upper
                examples.append((write_fields(rows,n.bit_length()),word))
                total+=len(rows)
        for start in range(0,len(examples),64):
            eval_batch(circuit,outputs,examples[start:start+64])
        if n==8:
            assert len(negations(circuit))==3 < n.bit_length()
        reports.append((n,r,len(examples),total,len(circuit.gates),len(negations(circuit))))
    return reports


def sorted_chain(n,d,extra):
    # Retain all common signs on a multiply changing triple, and all
    # seven on a stable or singly changing triple.
    words=[(1<<n)-1 ^ (((1<<s)-1)<<(n-d)) for s in range(d+1)]
    bad={scope:{tuple(-v if w>>(v-1)&1 else v for v in scope) for w in words}
         for scope in combinations(range(1,n+1),3) if sum(v>n-d for v in scope)>=2}
    keep=[]
    for word in words:
        rows=canonical(saturated_rows(n,word))
        keep.append([row for row in rows if row not in bad.get(tuple(map(abs,row)),())])
    assert len({len(rows) for rows in keep})==1
    holes=2*comb(d,2)*(n-d)+3*comb(d,3)
    assert len(keep[0])==7*comb(n,3)-holes
    protected={(1,2,j) for j in range(3,n+1)}
    spare=[i for i,row in enumerate(keep[0]) if tuple(map(abs,row)) not in protected]
    erase=set(spare[:extra])
    prev=None
    for rows,word in zip(keep,words):
        rows=[row for i,row in enumerate(rows) if i not in erase]
        assert len(rows)==7*comb(n,3)-holes-extra and list(rows)==canonical(rows)
        assert all(row_holds(row,word) for row in rows)
        assert all(sum(tuple(map(abs,row))==scope for row in rows)==7 for scope in protected)
        raw=write_fields(rows,n.bit_length())
        assert prev is None or raw_increases(prev,raw)
        prev=raw
    return n,d,holes+extra,len(keep[-1])-extra


if __name__=='__main__':
    print('signed optimum alignments and actually retained endpoint rows',alignments(),flush=True)
    print('all small simultaneous decreasing pairs and side-six optimum',minimum_simultaneous(),flush=True)
    print('complete ordered catalogues, examined pairs and largest boundary excess',direct_census(),flush=True)
    print('single deletion tests and exact changes on eleven-bit windows',local_edits(),flush=True)
    print('original paid circuits: n, r, assignments, signed rows, gates, NOTs',check_actual_circuits(),flush=True)
    for args in ((8,2,1),(12,3,7),(16,4,17)):
        print('simultaneously sorted complete chain',sorted_chain(*args),flush=True)
    for n,r in ((64,64),(256,4096),(1024,65536),(65536,65536),(65536,268435456)):
        h,weights,a,b=rank_interval(n,r)
        print('symbolic certified levels, paid search gates, indexed full inverter',n,r,b-a+1,(b-a).bit_length(),n.bit_length())
