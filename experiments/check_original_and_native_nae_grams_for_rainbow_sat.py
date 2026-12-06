"""Test the scope and sharpness of direct signed-triangle rounding at the OR cutoff."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import acos, cos, pi, sin, sqrt

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from mixed_nae_rounding_at_the_original_clause_cutoff import gram_inequalities, tri_bad_interval


def rank_one_checks():
    colors = tuple(permutations(range(3),2))
    signed = 0
    for arcs in product(colors,repeat=3):
        for signs in product(range(2),repeat=3):
            observed = [a[s] for a,s in zip(arcs,signs,strict=True)]
            if len(set(observed)) != 3:
                continue
            for order in permutations(range(3)):
                bits = [order.index(a[0]) < order.index(a[1]) for a in arcs]
                vals = [b ^ s for b,s in zip(bits,signs,strict=True)]
                assert sum(vals) in (1,2)
                spin = [2*b-1 for b in vals]
                assert sum(x*y for x,y in combinations(spin,2)) == -1
                signed += 1
    return signed


def sharp_source():
    rows = []
    for j,(a,b) in enumerate(((0,0),(0,1),(1,0),(1,1),(0,0))):
        for i in range(2):
            sign = 1 if j==0 or (j!=4 and i==0) else -1
            rows.append(tuple(sign*v for v in (1+i,3+(i^a),5+(i^b))))
    assert len(rows)==len(set(rows))==10
    assert set(Counter(abs(l) for r in rows for l in r).values())=={5}
    names, inequalities = gram_inequalities(rows)
    tetra = np.array([[1,1,1],[1,-1,-1],[-1,1,-1]])
    vectors = np.repeat(tetra,2,axis=0)
    gram = vectors@vectors.T
    assert list(names)==list(range(1,7))
    for terms,bound in inequalities:
        assert sum(a*gram[i,j] for i,j,a in terms)==3*bound
    for r in rows:
        assert {(abs(l)-1)//2 if l>0 else ((abs(l)-1)//2+1)%3 for l in r}=={0,1,2}
    for vals in product(range(2),repeat=3):
        bits = {v:vals[(v-1)//2] for v in names}
        costs = [sum(not any(bits[abs(l)]^(l<0)^s for l in r) for r in rows) for s in range(2)]
        assert costs == ([5,5] if len(set(vals))==1 else [0,0])
    lo,hi=tri_bad_interval(14)
    assert Fraction(4386991,10**8) < lo/2 < hi/2 < Fraction(4386992,10**8) < Fraction(1,16)
    return float(lo/2),float(hi/2)


def strict_extension():
    # These four positive triples have a proper NAE word and force four distinct
    # positive colors. The signed five-regular lift preserves both facts.
    raw = tuple(combinations(range(1,5),3))
    regular, names = regularize_five(raw)
    word = {n:int(v<=2) ^ (s==2) for (v,s,_),n in names.items()}
    assert all(0 < sum(word[abs(l)]^(l<0) for l in r) < 3 for r in regular)
    assert not any(all(len({p[v-1] for v in r})==3 for r in raw)
                   for p in product(range(3),repeat=4))
    assert set(Counter(abs(l) for r in regular for l in r).values())=={5}
    return len(regular)


def native_relaxation():
    covers = 0
    targets = []
    for signs in product((1,-1),repeat=3):
        old = tuple(s*v for s,v in zip(signs,(1,2,3),strict=True))
        for decorated in (False,True):
            anchor,n,blocks=print_native([old],decorated)
            r=np.array(blocks[0],dtype=int)
            states=np.arange(1<<(n-anchor),dtype=np.int32)
            words=np.zeros((len(states),n+1),dtype=np.uint8)
            for k in range(anchor+1,n+1):
                words[:,k]=(states>>(k-1-anchor))&1
            for exterior in product(range(2),repeat=4):
                words[:,1:anchor+1]=exterior
                actual=words[:,np.abs(r)]^(r<0)
                costs=np.sum(np.all(actual==actual[:,:,0:1],axis=2),axis=1)
                assert np.min(costs)==2
                covers+=len(states)

            vectors = np.zeros((n+1,4))
            vectors[1:4,2]=1
            vectors[anchor,0]=1
            head=anchor+1
            for j,l in enumerate(old):
                a=pi*(j+1)/4
                vectors[head,:2]=(cos(a),sin(a))
                vectors[head+1]=(-1 if l>0 else 1)*vectors[abs(l)]
                vectors[head+2,3]=1
                if decorated:
                    vectors[head+3,:2]=(-cos(a-pi/8),-sin(a-pi/8))
                head+=3+decorated
            vectors[head,3]=1
            assert head==n and np.allclose(np.linalg.norm(vectors[1:],axis=1),1)
            vec=vectors[np.abs(r)]*np.sign(r)[:,:,None]
            sums = sum(np.sum(vec[:,i]*vec[:,j],axis=1) for i,j in combinations(range(3),2))
            targets.append(float(max(1+sums)))
    assert np.allclose(targets,1-1/sqrt(2))
    return covers,len(targets),max(targets)


if __name__ == "__main__":
    print("independent signed rainbow orders, sharp expected OR price",rank_one_checks(),sharp_source(),flush=True)
    print("five-regular NAE instance obstructing all signed rainbows",strict_extension(),flush=True)
    print("all literal private words, angular constructions and optimal additive slack",native_relaxation(),flush=True)
