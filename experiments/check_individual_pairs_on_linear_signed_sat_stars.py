"""Verify the matching price, signed linear incidence, and complete words on both printers."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb
from random import Random
from struct import pack
from sys import argv

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import fit_bank_conflicts, numbered_bank_pair
from charging_active_cycles_when_choosing_numbered_sat_banks import conditional_numbered_pair
from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat, odd_literal_word
from completing_returned_sat_banks_on_weighted_pair_blocks import numbered_block_completions
from direct_native_costs_on_pooled_numbered_sat_stars import pool_stars
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from matching_individual_pairs_on_linear_signed_sat_stars import (
    CoupledLoss, bank_matching, best_cap, linear_banks, numbered_matching_pair, residual,
)
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from numbering_and_sibling_pairs_on_both_native_sat_printers import opposite_first_exterior, record_source


def table_checks():
    mu = residual(15,15)
    delta = mu-residual(14,15)
    cutoff = F(45,16)
    assert mu==F(405989817103029675,2**57) and delta==F(16450166124840233,2**57)
    for i,j in product(range(16),repeat=2):
        direct = sum(min(a,b)*comb(i,a)*comb(j,b)*3**(i+j-a-b)
                     for a in range(i+1) for b in range(j+1))
        assert F(direct,4**(i+j))==residual(i,j)<=mu*(i+j)/30
    assert all(residual(i,15)<=mu-(15-i)*delta for i in range(16))
    assert mu*608/609<cutoff<mu*609/610
    for d,t in ((609,305),(716,359),(717,359),(718,360)):
        density,cap = best_cap(d)
        excess = sum((i-t)*comb(d,i) for i in range(t+1,d+1))
        assert cap==t and density==(15-F(60*excess,d*2**d))/(1+t)
        gain = cutoff-mu+delta*density
        assert (gain>0)==(d<=717)
        if d==717:
            assert F(678,10**9)<gain<F(680,10**9)
    print('256 direct residuals and four full binomial cap optimizations.',flush=True)


def tile(degree=12, seed=91):
    q=61
    rng=Random(seed)
    supports=[]
    for b,a in product(range(q),range(degree)):
        sites=[1+j*q+(a*j+b)%q for j in range(60)]
        rng.shuffle(sites)
        supports.append([tuple(sorted(sites[i:i+2])) for i in range(0,60,2)])
    graph=nx.Graph()
    graph.add_edges_from(sorted(e for bank in supports for e in bank[:15]))
    forest=set()
    seen=set()
    for root in graph:
        if root not in seen:
            seen.add(root)
            for a,b in nx.bfs_edges(graph,root):
                seen.add(b)
                forest.add(tuple(sorted((a,b))))
    plant={v:rng.getrandbits(1) for v in range(1,60*q+1)}
    signed=[]
    for pairs in supports:
        honest=rng.randrange(2)
        slots=[]
        for side in range(2):
            sign_counts=[0,0]
            out=[]
            free=[]
            for a,b in pairs[15*side:15*(side+1)]:
                demand=int((a,b) not in forest)
                if side==1 and rng.randrange(10)==0:
                    demand=0
                other_neg=1^demand
                neg=rng.randrange(2)
                if side==honest and plant[a]==(plant[b]^other_neg):
                    neg=1^plant[a]
                elif demand:
                    free.append(len(out))
                out.append([a,b,other_neg,neg])
                if demand and len(out)-1 not in free:
                    sign_counts[neg]+=1
            for i in free:
                neg=int(sign_counts[1]<sign_counts[0])
                out[i][3]=neg
                sign_counts[neg]+=1
            slots.extend(v for a,b,d,neg in out for v in (a*(-1)**neg,b*(-1)**(neg^d)))
        signed.append(tuple(slots))
    i=next(i for i in range(1,len(signed)) if any(-v in signed[0] for v in signed[i]))
    signed[1],signed[i]=signed[i],signed[1]
    return signed,plant


def joined_tiles(count):
    frames,plant=tile()
    root=1
    seam=next(v for v in sorted(plant) if v>1 and plant[v]==plant[root])
    last=None
    fresh=0
    lifted=[]
    witness={}
    for _ in range(count):
        names={}
        for v in sorted(plant):
            if v==root and last is not None:
                names[v]=last
            else:
                fresh+=1
                names[v]=fresh
            assert witness.setdefault(names[v],plant[v])==plant[v]
        lifted.extend(tuple(names[abs(v)]*(1 if v>0 else -1) for v in frame) for frame in frames)
        last=names[seam]
    return ordinary_rows(tuple(enumerate(lifted))),witness


def stars_of(raw):
    return {abs(raw[j][0]):raw[j:j+30] for j in range(0,len(raw),30)}


def graph_checks():
    for k in (1,2,4):
        raw,plant=joined_tiles(k)
        assert loss(raw,optimal_word(raw,plant))==0
        graph=nx.Graph()
        graph.add_edges_from((abs(a),abs(b)) for _,a,b in raw)
        assert nx.is_connected(graph) and not nx.is_bipartite(graph)
        stars=stars_of(raw)
        banks,hosts=linear_banks(stars)
        assert max(map(len,hosts.values()))==(12 if k==1 else 24)
        assert len({tuple(h) for h in hosts.values()})==len(hosts)
        assert opposite_first_exterior(record_source(raw))
        assert odd_literal_word(raw) is None
        assert all(named_two_sat(plant,[(a,b) for p,a,b in raw if (p<0)==side]) is None
                   for side in (0,1))
        coords={v:(v,0) for v in plant}
        factors=pool_stars(((s,1) for s in stars.values()),coords,keep_bank_order=True)
        fit=fit_bank_conflicts(factors)
        assert not fit.clauses and not any(fit.word.values())
        costs=tuple(loss(raw,optimal_word(raw,dict.fromkeys(plant,flip))) for flip in (0,1))
        assert costs==(3805*k,3466*k)
        if k==1:
            damaged=dict(stars)
            p,q=tuple(stars)[:2]
            common={abs(v) for _,a,b in stars[p] for v in (a,b)}.intersection(
                    abs(v) for _,a,b in stars[q] for v in (a,b))
            assert len(common)==1
            p_name=next(abs(v) for _,a,b in stars[p] for v in (a,b) if abs(v) not in common)
            q_name=next(abs(v) for _,a,b in stars[q] for v in (a,b) if abs(v) not in common)
            damaged[q]=[(r,*(p_name if abs(v)==q_name else v for v in (a,b))) for r,a,b in stars[q]]
            try:
                linear_banks(damaged)
            except ValueError as error:
                assert "share more than one" in str(error)
            else:
                raise AssertionError("a second shared site passed")
        print('Joined tiles',k,len(stars),len(plant),costs,flush=True)


def conditioning_checks():
    raw,_=joined_tiles(1)
    banks,hosts=linear_banks(stars_of(raw))
    matching,_=bank_matching(banks,hosts)
    law=CoupledLoss(banks,hosts,matching)
    rng=Random(929)
    checked=0
    for i in range(16):
        roots=sorted({r for arm in law.banks[i] for pair in arm for r,_ in pair})
        base={r:rng.getrandbits(1) for r in roots}
        for size in range(8):
            free=rng.sample(roots,size)
            frozen={r:b for r,b in base.items() if r not in free}
            exact=[0,0]
            for bits in product(range(2),repeat=size):
                current=frozen | dict(zip(free,bits))
                for flip in (0,1):
                    exterior={v:current.get(u,0)^d^flip for v,(u,d) in law.coords.items()}
                    a,b=banks[i]
                    exact[flip]+=min(sum(all(exterior[abs(l)]==(l<0) for l in row) for row in arm)
                                     for arm in (a,b))
            assert tuple(x*4**30//2**size for x in exact)==law.local(i,frozen)
            checked+=2
    bits,costs,mean,_=law.fill(True)
    assert min(costs)<45*len(banks)/16 and mean<len(banks)*residual(15,15)
    assert costs==tuple(loss(raw,optimal_word(raw,{v:b^k for v,b in bits.items()})) for k in (0,1))
    print('Direct pinned tail numerators',checked,'balanced costs',costs,flush=True)


def read_print(decorated):
    raw,_=joined_tiles(1)
    printed=printed_rows(raw,decorated)
    fingerprint=sha256()
    for row in printed:
        fingerprint.update(pack('<iii',*row))
    prices={}
    for mode in ('one bank','both banks','independent'):
        outputs,stats=numbered_matching_pair(printed,mode=mode)
        prices[mode]=verify(printed,outputs)
        print(mode,prices[mode],stats,flush=True)
    for kind,reader in (('bank',numbered_bank_pair),('signed fork',lambda p:matched_numbered_pair(p,4)),
                        ('cycles',conditional_numbered_pair),
                        ('blocks',lambda p:next(numbered_block_completions(p,exact=True)))):
        answer=reader(printed)
        prices[kind]=verify(printed,zip(answer.words,answer.costs))
    assert prices=={'one bank':(1112,1199),'both banks':(1189,1147),'independent':(1133,1011),
                    'bank':(3805,3466),'signed fork':(3805,3466),'cycles':(3805,3466),
                    'blocks':(3777,3465)}
    print('Original native stream',len(printed),fingerprint.hexdigest(),prices,flush=True)


def verify(printed,outputs):
    costs=[]
    for word,reported in outputs:
        actual=sum(not any(word[abs(v)]==(v>0) for v in row) for row in printed)
        assert actual==reported
        costs.append(actual)
    return tuple(costs)


if __name__=='__main__':
    if argv[1:]==['--bare']:
        read_print(False)
    elif argv[1:]==['--decorated']:
        read_print(True)
    else:
        table_checks()
        graph_checks()
        conditioning_checks()
