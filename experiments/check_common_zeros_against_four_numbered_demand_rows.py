"""Price four simultaneous demand counts and stream the two honest words."""
from fractions import Fraction
from functools import cache
from itertools import product
from types import SimpleNamespace

import numpy as np

from crossed_charge_graphs_with_separate_token_pools import Cross, FrozenForest, module
from dense_checks_on_numbered_demand_intervals import Dense, checks, columns, projective
from shared_integer_from_numbered_cubic_tables import Space


def group_law(q,cols):
    points = projective(q,len(cols[0]))
    assert set(cols)<=set(points) and len(cols)==len(set(cols))
    return [sum(1<<j for j,y in enumerate(cols)
                if sum(a*b for a,b in zip(y,row))%q==0) for row in points]


def verify_codes():
    c = columns()
    a,b = (group_law(q,c[q]) for q in (3,5))
    sizes = [(x&y).bit_count() for x,y in product(a,b)]
    assert min(sizes)==1 and len(sizes)==121*156
    print('common zeros, min, max, pairs, sharp',min(sizes),max(sizes),
          len(sizes),sizes.count(1))
    # At weight three and four over-count the two pure factors. For a
    # fixed ternary support S the shortened 5-dimension is at most |S|-2.
    error = (Fraction(80+624+80*4,14**3)
             +Fraction(80+624+80*65,14**4)+Fraction(15**4-1,14**5))
    assert error<1
    print('rank-four normalized Fourier error at most',error)
    matrices = {q:checks(q,v) for q,v in c.items()}
    for q,rows in matrices.items():
        print('q, rank, minimum generator weight',q,len(rows),
              min(sum(bool(x) for x in r) for r in rows))
    return matrices


@cache
def paper(q,count):
    p,raw,private = module(q,count)
    return p,np.array(raw,dtype=np.int32),np.array(private),np.array(tuple(p.source))


@cache
def complete(q,bits):
    p,_,private,names = paper(q,len(bits))
    word = dict(zip(names,bits,strict=True))
    flow,cost = FrozenForest(p).complete(p,q,word)
    assert cost==0
    for v,edges in p.inc.items():
        view = p.view(q,v,word.get(p.pin.get(v),0),(flow[e] for e in edges))
        for j,b in view.items():
            assert word.setdefault(j,b)==b
    return np.array([word[j] for j in private],dtype=np.uint8)


@cache
def banks(side,excess):
    p = SimpleNamespace(mask=tuple(range(4,137)))
    z = {3:0, **{4+j:int(j<60+excess) for j in range(133)}}
    rows = np.array(list(Cross.banks(p,range(133),side,137,z)),dtype=np.int32)
    return rows,np.array([z[j] for j in range(137,max(z)+1)],dtype=np.uint8)


def verify_print(p):
    x = p.word([13*p.sign]*len(p.pools))
    control = p.controls(p.sign,x)
    assert set(control)==set(range(1,p.start))
    costs = [sum(len(paper(q,len(r))[2]) for q,r,_ in p.packets),
             len(p.pools)*120*(2*133-2)]
    word = np.full(p.start+sum(costs),2,dtype=np.uint8)
    for j,b in control.items():
        word[j] = b
    def score(rows):
        assert ((word[abs(rows)]==(rows>0)).any(axis=1)).all()
        return len(rows)
    count = score(np.array(p.header,dtype=np.int32))
    start = p.start
    for q,seq,_ in p.packets:
        _,raw,private,names = paper(q,len(seq))
        rename = np.zeros(max(max(private),max(names))+1,dtype=np.int32)
        rename[names] = seq
        rename[3] = 3
        end = start+len(private)
        rename[private] = np.arange(start,end)
        local = tuple(control[abs(i)]^int(i<0) for i in seq)
        word[start:end] = complete(q,local)
        count += score(rename[abs(raw)]*np.sign(raw))
        start = end
    assert start==p.start+costs[0]
    for group,side in zip(p.pools,p.swaps,strict=True):
        rows,private = banks(side,13*p.sign)
        end = start+len(private)
        rename = np.zeros(137+len(private),dtype=np.int32)
        rename[3] = 3
        rename[4:137] = [p.mask[j] for j in group]
        rename[137:] = np.arange(start,end)
        word[start:end] = private
        count += score(rename[abs(rows)]*np.sign(rows))
        start = end
    assert start==len(word) and word[1:].max()==1
    print('honest sign, groups, packets, named bits, satisfied, diagonal labels',
          p.sign,len(p.pools),len(p.packets),start-1,count,2*(start-1)+7*count,flush=True)


def verify_rows(p,matrices):
    for beta in (p.sign,1-p.sign):
        log = {}
        fields = p.numbered(beta,log)
        for q,rows in fields.items():
            assert len(rows)==len(matrices[q])
            # Recover the orientation, not any stored private link bit.
            pulled = Space(q)
            for row in rows:
                c = row.get((),0)
                labels = {}
                for j,g in enumerate(p.pools):
                    vals = set()
                    for i in g:
                        v = row.get((p.ids[i],),0)
                        c += v*int(p.mask[i]<0)
                        vals.add(v*(1 if p.mask[i]>0 else -1)%q)
                    a, = vals
                    labels[j,] = a
                assert (c-(beta+p.sign)*sum(labels.values()))%q==0
                pulled.add(labels)
            for row in matrices[q]:
                pulled.add({(i,):a for i,a in enumerate(row)})
            assert len(pulled.rows)==len(rows)
            excess = 14*(beta+p.sign)%15
            p.controls(beta,p.word([excess%q]*len(p.pools)),field_only=q)
        print('sign, trial, ranks, packet clauses',p.sign,beta,
              [len(v) for v in fields.values()],log['modular clauses'],flush=True)


if __name__=='__main__':
    matrices = verify_codes()
    for sign in (0,1):
        p = Dense(matrices,sign)
        verify_print(p)
        verify_rows(p,matrices)
