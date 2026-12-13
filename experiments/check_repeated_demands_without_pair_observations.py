"""Same shuffled demand test, now with hidden unequal clause multiplicities."""
from collections import Counter
from types import SimpleNamespace

from check_untyped_partition_demands_after_an_arbitrary_shuffle import (
    observations, Demands, Injections)
from exact_loss_from_the_shuffled_affine_columns import Quotient, bits, loss_tables
from signed_corners_of_unmarked_affine_planes import decide, preliminary


def repeated(p):
    rows = []
    for j,row in enumerate(p.rows):
        # Include a non-padding scope above the old padding threshold.
        copies = 8 if j==8 else (1+(j%3) if j%13==0 or j<10 else 1)
        rows.extend([row]*copies)
    return SimpleNamespace(n=p.n,L=2*p.n+7*len(rows),rows=rows)


def read(columns,marker):
    q = Quotient(columns,marker)
    try:
        preliminary(q)
    except ValueError:
        assert sum(v.copies()>=7 for v in q.planes.values())>=2
    else:
        raise AssertionError("previous threshold unexpectedly selected a pad")
    stats = {}
    hist = loss_tables(q,stats,peel=True)
    assert stats["forced"]==stats["switches"]
    corners = {s:{bits(t) for t,w in enumerate(h) if w} for s,h in hist.items()}
    return hist,stats,[decide(q,corners,b) for b in range(2)]


def test(p):
    data = repeated(p)
    (columns,zeros,marker),perm = observations(data,276373)
    print("columns",data.L,"erased",len(zeros),"kappa",p.k,flush=True)
    del zeros
    hist,stats,trials = read(columns,marker)
    print("local choices",stats,flush=True)
    # Reveal the permutation only to verify the result.
    true = Counter(tuple(sorted(perm[2*abs(i)-2+int(i<0)] for i in row)) for row in data.rows)
    opp = {j:perm[i^1] for i,j in enumerate(perm[:2*p.n])}
    predicted = {tuple(sorted(i if b else opp[i] for i,b in zip(s,bits(t)))):k
                 for s,h in hist.items() for t,k in enumerate(h) if k}
    assert true==predicted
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
        k = getattr(p,"size",0)
        assert bounds==(k,n-k)
        assert bool(joint)==(bit==p.k or n==14)
        print(n,bit,ids[:3],"flip",flip,"reversals",signs.count(-1),
              "residues",spaces[3][1],spaces[5][1],values,bounds,joint,flush=True)


if __name__=="__main__":
    for k in range(2):
        test(Demands(k))
        test(Demands(k,spread=14))
        test(Injections(k))
