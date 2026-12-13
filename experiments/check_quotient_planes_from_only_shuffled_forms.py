"""Quotient recovery, an adversarial basis and a signed collision on a cycle."""
from collections import Counter
from itertools import combinations, product
from random import Random
from types import SimpleNamespace

from check_untyped_partition_demands_after_an_arbitrary_shuffle import observations, Demands
from numbered_affine_partitions_of_demands import compare
from quotient_planes_in_anonymous_diagonal_forms import Quotient, plus


def small():
    for n in (4,5):
        edges = list(combinations(range(n),2))
        triples = list(combinations(range(n),3))
        plist = []
        for t in triples:
            p,q,r = [1<<edges.index(e) for e in combinations(t,2)]
            plist.append(frozenset([p,q,r,p^q,p^r,q^r,p^q^r]))
        pts = set().union(*plist)
        planes=set()
        for x,y,z in combinations(pts,3):
            rep=frozenset((x,y,z,x^y,x^z,y^z,x^y^z))
            if len(rep)==7 and rep<=pts:
                planes.add(rep)
        assert planes==set(plist)
        print('full',n,len(pts),len(planes))


def erased():
    for m in (0,1):
        packet,p=observations(Demands(m))
        try:
            compare(packet[0],[],packet[2])
        except AssertionError:
            print('older parser refused erased 13',m,len(packet[0]))
        else:
            assert False


def change(columns,marker,seed,dense=False):
    """An additional affine bijection mixing literal and pair coordinates."""
    rng = Random(seed)
    n = max(f[-1] for f in columns)
    order = list(range(1,n+1))
    rng.shuffle(order)
    axes = [{0}]+[{i} for i in order]
    if dense:
        # Compose invertible transvections in random order, then translate.
        for _ in range(8*n):
            a,b = rng.sample(order,2)
            axes[a] ^= axes[b]
    else:
        rng.shuffle(order)
        for a,b in zip(order[::2],order[1::2]):
            axes[a] ^= axes[b]
    for i in order:
        if rng.getrandbits(1):
            axes[i].add(0)

    def apply(f):
        return plus(*(axes[i] for i in f))
    return [apply(f) for f in columns],apply(marker)


def shuffled():
    rng = Random(662871)
    for trial in range(72):
        n = rng.randint(4,10)
        rows = []
        for t in combinations(range(1,n+1),3):
            for _ in range(rng.randrange(9)):
                rows.append(tuple(i if rng.getrandbits(1) else -i for i in t))
        (columns,_,marker),perm = observations(SimpleNamespace(
            n=n,rows=rows,L=2*n+7*len(rows)),9812+trial)
        q = Quotient(*change(columns,marker,5063+trial,True))
        ref = Counter(tuple(sorted(min(perm[2*abs(x)-2],perm[2*abs(x)-1])
                                   for x in row)) for row in rows)
        assert {s:p.copies() for s,p in q.planes.items()}==ref
    print("dense affine tests",trial+1)


def collision():
    """An invertible change gives the SAME columns but four different clauses."""
    edge = [(1,2),(2,3),(3,4),(4,1)]
    pairs = edge+[(j,5) for j in range(1,5)]
    axis = {frozenset(e):(i,) for i,e in enumerate(pairs,6)}
    def linearization(i,j,t):
        # [x_i=t][x_5=0] as a linear form in single and pair moments.
        return plus(axis[frozenset((i,j))],(i,),() if t else (0,5))
    def packet(change_basis):
        out = []
        clauses = []
        for r,(i,j) in enumerate(edge):
            t = r%2
            d = t^change_basis
            clauses.append((i,j,d))
            ij = axis[frozenset((i,j))]
            if change_basis:
                ij = plus(ij,linearization(i,5,t),linearization(j,5,t),(0,5))
            u,v = linearization(i,5,d),linearization(j,5,d)
            w = plus(ij,() if d else (0,i,j))
            a,b,c = ((i,) if d else (0,i)),((j,) if d else (0,j)),(0,5)
            out.extend([u,v,w,plus(u,v,c),plus(u,w,a),plus(v,w,b),
                        plus(u,v,w,a,b,c,(0,))])
        literals = [f for i in range(1,6) for f in ((i,),(0,i))]
        return literals+sorted(out),clauses

    (cols,h),(alt,g) = (packet(x) for x in (0,1))
    assert cols==alt and len(cols)==38 and set(h).isdisjoint(g)
    q = Quotient(cols,(5,))
    assert len(q.planes)==4 and q.rank==8
    def losses(rows,x):
        return sum(x[i-1]==x[j-1]==d and not x[-1] for i,j,d in rows)
    costs = [(losses(h,x),losses(g,x)) for x in product(range(2),repeat=5)]
    assert all(a==b for a,b in costs)
    print("equal observations",len(cols),"different triples of signs",len(h),
          "equal loss on",len(costs),"inputs")


if __name__=="__main__":
    small()
    shuffled()
    collision()
    erased()
