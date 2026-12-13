"""Unordered necessary binary restrictions, with no roles or pinned names forwarded.

The controls generate a sparse subset, not the much larger tensor. The proof
separately bounds every possible extra forced equality of the full reader.
"""

from array import array
from hashlib import sha256
from itertools import product
from random import Random
from struct import pack

from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from two_injections_for_growing_cubic_charge_demands import Injections
from shuffled_diagonal_supports_of_shared_demands import from_pairs

BINARY = tuple(product(range(2),repeat=3))


def needed(p,mark,permutation):
    """Keep signed consequences of the pad and the marker, indexed by actual labels."""
    fixed = {1:mark,2:mark,3:0,4:0,5:0,p.last:p.k}
    for j in range(1,p.n+1):
        if j not in fixed:
            yield permutation[2*j-2],permutation[2*j-1],6
    for i,row in enumerate(p.rows):
        scope = tuple(sorted(map(abs,row)))
        miss = tuple(int(-j in row) for j in scope)
        active = []
        for r,values in enumerate(x for x in BINARY if x!=miss):
            if all(j not in fixed or fixed[j]==bit for j,bit in zip(scope,values)):
                active.append((permutation[2*p.n+7*i+r],values))
        assert active
        for name,values in active:
            for h,j in enumerate(scope):
                if j in fixed:
                    continue
                x = permutation[2*j-2+values[h]]
                copies = sum(z[h]==values[h] for _,z in active)
                # The record requires this value. With only one compatible
                # record the implication also goes the other way.
                yield name,x,9 if copies==1 else 11


def shuffled(p,mark,seed):
    if p.L>=1<<30:
        raise ValueError('packed finite test uses 30-bit labels')
    rng = Random(seed)
    perm = array("I",range(p.L))
    rng.shuffle(perm)
    stream = array("Q")
    for u,v,mask in needed(p,mark,perm):
        if rng.getrandbits(1):
            u,v = v,u
            if mask==11:
                mask = 13
        stream.append((u<<34)|(v<<4)|mask)
    rng.shuffle(stream)
    return perm,stream


def pairs(stream):
    for z in stream:
        yield z>>34,(z>>4)&((1<<30)-1),z&15


def run(p,mark,seed):
    perm,stream = shuffled(p,mark,seed)
    result = from_pairs(pairs(stream))
    ids, = result.choices()
    copies = getattr(p,"size",0)+1
    group = result.isolated if copies==1 else result.repeated
    assert all(len(a)==len(b)==copies for a,b in group)
    # Open the producer's numbering only for verification.
    inverse = {i:j for j,i in enumerate(perm[:2*p.n])}
    recovered = []
    for a,b in group:
        x, = [inverse[t] for t in a if t in inverse]
        y, = [inverse[t] for t in b if t in inverse]
        assert x^y==1
        recovered.append((x//2+1,x%2))
    assert sorted(i for i,_ in recovered)==list(range(6,p.last))
    n = len(ids)
    assert n==p.last-6 and ids==tuple(sorted(ids))
    digest = sha256(b"".join(pack("<I",i) for i in ids)).hexdigest()
    print(p.k,mark,p.L,len(stream),n,copies,ids[:3],sum(v for j,v in recovered),digest,flush=True)
    return ids,group,perm,recovered


if __name__=="__main__":
    run(Demands(0),1,276373)
    run(Demands(1,spread=14),0,276373)
    run(Injections(0),1,276373)
