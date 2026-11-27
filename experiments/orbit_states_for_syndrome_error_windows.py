"""Exact affine permutation, coherent-orbit and threshold-sharing controls."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def dot(a,b):
    return (a&b).bit_count()%2


def partitions(size,generators):
    labels=[None]*size
    for root in range(size):
        if labels[root] is not None:
            continue
        labels[root]=root
        todo=[root]
        while todo:
            s=todo.pop()
            for gen in generators:
                z=gen[s]
                if labels[z] is None:
                    labels[z]=root
                    todo.append(z)
    return labels


def check_model(r,rows):
    size=1<<r
    gens=[]
    windows=[]
    for b,v,controls in rows:
        # An empty list of forcing controls denotes a fully permitted window.
        windows.append({s for s in range(size) if not any(dot(s,l)^c for l,c in controls)})
        for l,c in controls:
            assert not dot(b,l)
            images=tuple(i ^ ((b | v<<r) if dot(i%size,l)^c else 0)
                         for i in range(2*size))
            assert all(images[images[i]]==i for i in range(2*size))
            assert all(images[i]==(images[0]^images[i&-i]^images[i&(i-1)])
                       for i in range(1,2*size))
            gens.append(images)
    orbit=partitions(2*size,gens)
    good=sum(orbit[s]!=orbit[s+size] for s in range(size))
    permits=F(sum(map(len,windows)),len(rows)*size)
    # Equivalent labels are sufficient in the auxiliary register. h_s uses
    # two coordinates of amplitude ±1/sqrt(2) or is exactly zero.
    if good:
        probs=[]
        for x in range(size):
            accum=Counter()
            for s in range(size):
                sign=(-1)**dot(x,s)
                accum[orbit[s]]+=sign
                accum[orbit[s+size]]-=sign
            probs.append(F(sum(t*t for t in accum.values()),2*size*good))
        assert sum(probs)==1
        error=sum(p*F(sum(dot(x,b)^v for b,v,_ in rows),len(rows))
                  for x,p in enumerate(probs))
        assert error*F(good,size)<=permits
    cycle_system=[]
    for (b,v,_),W in zip(rows,windows):
        for s in range(size):
            if s not in W:
                cycle_system.append(((1<<s)^(1<<(s^b)),v))
    # Use truth tables only on the eight-point control.
    if size<=8:
        feasible=any(all(dot(mask,f)==v for mask,v in cycle_system) for f in range(1<<size))
        assert feasible==(good==size)
    return good


def group_control():
    rng=Random(3103)
    buckets=Counter()
    for r in (3,4):
        size=1<<r
        for _ in range(140):
            rows=[]
            for __ in range(r+2):
                b=rng.randrange(1,size)
                choices=[l for l in range(size) if not dot(l,b)]
                controls=[(rng.choice(choices),rng.randrange(2)) for j in range(rng.randrange(3))]
                rows.append((b,rng.randrange(2),controls))
            good=check_model(r,rows)
            buckets['all' if good==size else 'mixed' if good else 'none']+=1
    assert len(buckets)==3
    return dict(buckets)


def share_control():
    # Three syndromes, two distinguish their lifted orbits. Three shares
    # over F5 with threshold two. Include the identities of revealed sites.
    measures=[]
    for secret in (0,1):
        law=Counter()
        for public in product(range(3),repeat=3):
            for slope in range(5):
                shares=tuple((secret+(i+1)*slope)%5 if s else None
                             for i,s in enumerate(public))
                law[public,shares]+=F(1,135)
        measures.append(law)
    p,q=measures
    dist=sum(abs(p[a]-q[a]) for a in set(p)|set(q))/2
    assert dist==sum(comb(3,h)*F(2,3)**h*F(1,3)**(3-h) for h in (2,3))
    return dist


if __name__=='__main__':
    print("affine masked systems by number of good syndromes:",group_control())
    print("share-amplified statistical distance:",share_control())
