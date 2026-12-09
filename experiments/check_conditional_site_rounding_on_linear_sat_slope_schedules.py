"""Signed slope schedules on which named-order conditional rounding has an exact score."""

from collections import defaultdict, deque
from fractions import Fraction
from math import gcd
from hashlib import file_digest
from itertools import product
from pathlib import Path
from random import Random
from struct import iter_unpack
from sys import argv

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import fit_bank_conflicts, pooled_trials
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_propagated_horn_words_on_numbered_sat_squares import packed_word_digest
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat, odd_literal_word
from charging_active_cycles_when_choosing_numbered_sat_banks import fit_cycle_charges
from completing_returned_sat_banks_on_weighted_pair_blocks import physical_bank_word, price_fixed_banks
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from matching_individual_pairs_on_linear_signed_sat_stars import (
    CoupledLoss, bank_matching, critical_tails, linear_banks, residual,
)
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from packed_numbered_words_on_physical_sat_conflicts import PackedNative

# One literal-negation mask for each pair of slopes. The second slope reverses all literals.
MASKS = tuple(int(s,16) for s in """
7f29ac31e7bf910 2f6816129062820 ebd9bea3dac7f84 61eaaa586ad067b f5e44a8fb8c5865
72a11622d9297f3 e0e3c9e7964ef97 89c080b420dc709 7b0c05b572a5a1c 77c0a75a1beb69d
c6c64c016e2ceed b1e1ff62f65ddab 935cfb4cbc127c1 fa84bfe63691e01 207b137832a6f55
d7471f3bd3c9700 63aa387395ddeec b4a9b1056a1f639 bceee5745eb027f a31da14d054704a
08e68a7976d8140 ce9be360c818d72 9e8b2551c293212 7757f70623ef240 a6f03f2511de88a
51e116b1a47e9e4 5722b27578b3d63
""".split())
PLANT=0x77ddf88b54b8651


def schedule():
    rng=Random(41)
    result=[]
    for mask in MASKS:
        columns=list(range(60))
        rng.shuffle(columns)
        for flip in (0,1):
            result.append(tuple((j,(mask>>j&1)^flip) for j in columns))
    return result


def raw_tile(q):
    frames=schedule()
    return ordinary_rows(tuple((a,tuple((1+j*q+(a*j+b)%q)*(-1 if neg else 1)
                                        for j,neg in frame))
                               for b,a in product(range(q),range(len(frames)))
                               for frame in (frames[a],)))


def conditional_on_columns(frame,pins):
    counts=[[0,0,0],[0,0,0]]
    for i in range(30):
        pair=frame[2*i:2*i+2]
        if all(j not in pins or pins[j]==neg for j,neg in pair):
            counts[i>=15][sum(j not in pins for j,_ in pair)]+=1
    return sum(a*b for a,b in zip(*(critical_tails(*arm) for arm in counts)))


def certificate():
    frames=schedule()
    initial=54*residual(15,15)
    pins={}
    for j in range(60):
        values=[]
        for bit in (0,1):
            pins[j]=bit
            values.append(Fraction(sum(conditional_on_columns(f,pins) for f in frames),4**30))
        assert values[0]<=values[1] and sum(values)==2*initial
        pins[j]=0
        initial=values[0]
    assert initial==152>Fraction(45*54,16)
    reverse={}
    for j in range(59,-1,-1):
        totals=[]
        for bit in (0,1):
            reverse[j]=bit
            totals.append(sum(conditional_on_columns(f,reverse) for f in frames))
        reverse[j]=int(totals[1]<totals[0])
    assert sum(v<<j for j,v in reverse.items())==0xa42207b9b071ae
    assert sum(conditional_on_columns(f,reverse) for f in frames)==110*4**30
    assert [(60*q)%(60*q-54*59) for q in (61,67,71,73,79)]==[342,684,1038,798,78]
    for a,frame in enumerate(frames):
        arm=(a//2)%2
        for i in range(15*arm,15*(arm+1)):
            (j,n),(k,m)=frame[2*i:2*i+2]
            assert ((PLANT>>j&1)^n)!=((PLANT>>k&1)^m)
    base=[((61+a)*(1 if i<15 else -1),(1+j)*(-1)**neg,(1+k)*(-1)**other)
          for a,f in enumerate(frames) for i,((j,neg),(k,other)) in
          enumerate(zip(f[::2],f[1::2]))]
    assert odd_literal_word(base) is None
    edges=defaultdict(list)
    for a,f in enumerate(frames):
        for (j,_),(k,_) in zip(f[::2],f[1::2]):
            voltage=a*(k-j)
            edges[j].append((k,voltage))
            edges[k].append((j,-voltage))
    potential={0:0}
    queue=deque(potential)
    divisor=0
    while queue:
        j=queue.popleft()
        for k,d in edges[j]:
            if k in potential:
                divisor=gcd(divisor,potential[j]+d-potential[k])
            else:
                potential[k]=potential[j]+d
                queue.append(k)
    graph=nx.Graph()
    graph.add_edges_from((j,k) for j in edges for k,_ in edges[j])
    assert len(potential)==60 and divisor==1 and not nx.is_bipartite(graph)
    fixed=[named_two_sat(range(1,61),[(a,b) for p,a,b in base if (p<0)==side])
           for side in (0,1)]
    assert fixed==[None,None]
    print('Sixty exact named-order choices. Planted antipodal words 0/0. '
          'Constant-pivot binary feasibility',tuple(x is not None for x in fixed),flush=True)


def emitted(folder):
    raw=raw_tile(61)
    for dec,tag in ((False,'bare'),(True,'decorated')):
        path=folder/f'linear-slope-{tag}.rows'
        print('Emitted',path.name,write_native(path,raw,dec),flush=True)


def receive(path):
    # Every reader below starts from the same serialized signed clauses.
    expected_hashes={
        'linear-slope-bare.rows':'640222ca4363fb388e65f6520ae76a32647cfc991546135f8245d98c5c2f4126',
        'linear-slope-decorated.rows':'81ed2d210f7e612b97940b5ea55dd222561f3cc8582ebd87b262d88f5ff42b3b',
    }
    with path.open('rb') as stream:
        assert file_digest(stream,'sha256').hexdigest()==expected_hashes[path.name]
    expected={'one bank':(7374,7330),'independent':(9272,9272),'reverse independent':(6710,6710),
              'bank':(8703,8746),'cycles':(9272,9272),'blocks':(12524,12524),
              'optimized blocks':(9249,9249)}
    wire=PackedNative(path)
    raw=wire.raw
    stars={s.pivot:raw.rows[30*i:30*i+30] for i,s in enumerate(raw.stars)}
    banks,hosts=linear_banks(stars)
    graph=nx.Graph()
    graph.add_edges_from((abs(a),abs(b)) for _,a,b in raw.rows)
    assert nx.is_connected(graph) and not nx.is_bipartite(graph)
    zeros=dict.fromkeys(hosts,0)
    (length,coords,factors), = pooled_trials(raw,stars)
    assert length==1
    fit=fit_bank_conflicts(factors)
    fallback=tuple(wire.word(zeros,k) for k in (0,1))
    fallback_costs=tuple(c for _,c in fallback)
    for mode in ('one bank','independent','reverse independent','bank','cycles','blocks','optimized blocks'):
        pivots=None
        if mode in ('bank','cycles','blocks','optimized blocks'):
            orientation=fit.orientation
            if mode=='cycles':
                cycle=fit_cycle_charges(factors,max(2,len(stars).bit_length()-1))
                proposal=cycle.word if cycle else None
            elif mode=='bank':
                proposal=fit.word
            else:
                block=price_fixed_banks(factors,orientation,exact_limit=max(2,len(stars).bit_length()-1))
                proposal=block.exterior
                if mode=='blocks':
                    pivots=physical_bank_word(stars,coords,orientation)
            bits={v:proposal[coords[v][0]]^coords[v][1] for v in hosts} if proposal else zeros
            mean=None
        else:
            matching=bank_matching(banks,hosts)[0] if mode=='one bank' else {}
            law=CoupledLoss(banks,hosts,matching)
            if mode=='reverse independent':
                law.roots.reverse()
            bits,costs,mean,_=law.fill(False)
            if mode=='independent':
                assert bits==zeros and costs==(9272,9272)
                balanced,second,_,_=law.fill(True)
                assert balanced==zeros and second==costs
            if mode=='one bank':
                assert mean<45*len(banks)/16
        outputs=[wire.word(bits,bit,fixed_pivots=pivots) for bit in (0,1)]
        if mode in ('bank','cycles') and (max(fallback_costs),sum(fallback_costs)) < (
                max(c for _,c in outputs),sum(c for _,c in outputs)):
            outputs=fallback
        actual=tuple(w.score(wire.rows) for w,_ in outputs)
        assert actual==expected[mode]==tuple(c for _,c in outputs)
        print('Received',path.name,len(wire.rows),mode,actual,'mean',mean,
              *(packed_word_digest(w) for w,_ in outputs),flush=True)


def previous(path):
    wire=PackedNative(path)
    pair=matched_numbered_pair(iter_unpack('<iii',wire.rows),4)
    scores=tuple(sum(not any(word[abs(v)]==(v>0) for v in row)
                     for row in iter_unpack('<iii',wire.rows)) for word in pair.words)
    assert scores==pair.costs
    print('Public signed fork',path.name,pair.method,scores,flush=True)


if __name__=='__main__':
    if len(argv)==1:
        certificate()
    else:
        {'--emit':emitted,'--read':receive,'--prior':previous}[argv[1]](Path(argv[2]))
