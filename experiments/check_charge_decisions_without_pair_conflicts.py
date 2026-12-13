"""End-to-end sparse tests. Only affine diagonal columns and a marker are kept."""
from collections import Counter

from check_quotient_planes_from_only_shuffled_forms import change
from check_untyped_partition_demands_after_an_arbitrary_shuffle import (
    Demands,Injections,observations,original)
from numbered_affine_partitions_of_demands import exclusions
from quotient_planes_in_anonymous_diagonal_forms import Quotient
from signed_corners_of_unmarked_affine_planes import reconstruct,decide


def read(columns,marker):
    q = Quotient(columns,marker)
    corners,fixes = reconstruct(q)
    trials = tuple(decide(q,corners,b) for b in range(2))
    signed = exclusions(corners,q.opposite)
    return ({s:p.copies() for s,p in q.planes.items()},signed,trials,fixes,q.rank,q.classes)


def test(p,seed=276373,again=False):
    (columns,zeros,marker),perm = observations(p,seed)
    print("forms",len(columns),"erased",len(zeros),"sign",p.k,"seed",seed,flush=True)
    del zeros
    result = read(columns,marker)
    if again:
        assert read(*change(columns,marker,120127+seed))==result
        print("same numbered expression under a second affine change",flush=True)

    # Only the grader below sees true literals, scopes, corners or signs.
    scopes,miss,trials,fixes,rank,classes = result
    target = Counter(tuple(sorted(min(perm[2*abs(i)-2],perm[2*abs(i)-1])
                                  for i in row)) for row in p.rows)
    assert scopes==target and miss==original(p.rows,perm)
    print("rank, classes, scopes, distinct corners, resolutions",
          rank,classes,len(scopes),len(miss),fixes,flush=True)
    at = {v:j for j,v in enumerate(perm[:2*p.n])}
    for bit,(ids,spaces,values,bounds,joint) in enumerate(trials):
        old = [(at[i]//2+1,at[i]%2) for i in ids]
        assert sorted(i for i,_ in old)==list(range(6,p.last))
        n = len(ids)
        flip = old[0][1]==0
        assert set(spaces)=={3,5}
        for prime,(signs,r) in spaces.items():
            assert signs==tuple(1 if b==old[0][1] else -1 for _,b in old)
            assert r==(n+bit+p.k if flip else -bit-p.k)%prime
        size = getattr(p,"size",0)
        assert bounds==(size,n-size)
        assert bool(joint)==(p.k==bit or n==14)
        if p.k!=bit and n==14:
            assert joint==[0 if flip else 14]
        print("trial",bit,n,ids[:3],"complement",flip,"reversed",signs.count(-1),
              "residues",spaces[3][1],spaces[5][1],values,bounds,joint,flush=True)


if __name__=="__main__":
    for k in range(2):
        test(Demands(k),again=True)
        test(Demands(k,spread=14),seed=232079+k)
        test(Injections(k),again=k==0)
