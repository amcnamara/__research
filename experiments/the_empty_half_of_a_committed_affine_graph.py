"""Precommitted linear forms and exact probabilities of affine slice histories."""
from collections import defaultdict
from fractions import Fraction as F
from math import lcm

from one_activation_body_for_all_hashes_and_parity_masks import parity


def inner(h,J):
    """Greedily derandomize the two-sided exponential moment by exact integers."""
    assert h>=1 and J>=2
    plus=(J+1)**2
    minus=J**2
    length=8*h*J**2
    patterns=[[parity(a&b) for b in range(1,1<<h)] for a in range(1<<h)]
    weights=[(1,1)]*((1<<h)-1)
    elements=[]
    for _ in range(length):
        def cost(a):
            return sum(y if bit else x for bit,(x,y) in zip(patterns[a],weights,strict=True))
        a=min(range(1<<h),key=cost)
        elements.append(a)
        weights=[(x*minus,y*plus) if bit else (x*plus,y*minus)
                 for bit,(x,y) in zip(patterns[a],weights,strict=True)]
    return tuple(elements)


def mult(x,y,h,mod):
    z=0
    while y:
        if y&1:
            z ^= x
        y >>= 1
        x <<= 1
        if x>>h:
            x ^= mod
    return z


def primitive(h):
    """Find an irreducible polynomial by finding a full orbit of X."""
    assert h>=2
    for mod in range((1<<h)+1,2<<h,2):
        x=1
        for i in range(1,1<<h):
            x=mult(x,2,h,mod)
            if x in (0,1):
                if x and i==(1<<h)-1:
                    return mod
                break
    raise AssertionError


def bank(d,J):
    """Direct coefficient rows for a concatenated evaluation code.

    For compressed evaluation on a circuit see the accompanying note.
    """
    h=2
    while (1<<h)<J*((d+h-1)//h):
        h+=1
    mod=primitive(h)
    small=inner(h,J)
    output=[]
    for a in range(1<<h):
        powers=[1]
        for _ in range(1,(d+h-1)//h):
            powers.append(mult(powers[-1],a,h,mod))
        images=[mult(powers[i//h],1<<(i%h),h,mod) for i in range(d)]
        output.extend(sum(parity(b&x)<<i for i,x in enumerate(images)) for b in small)
    return h,tuple(output)


def bias(d,rows):
    return F(max(abs(sum((-1)**parity(v&a) for a in rows))
                 for v in range(1,1<<d)),len(rows))


def affine_path(d,rows):
    """All reachable affine regions. Condition the next row to be independent."""
    masks=[sum(parity(v&a)<<v for v in range(1<<d)) for a in rows]
    root=(1<<(1<<d))-1
    law={root:F(1)}
    layers=[law]
    for _ in range(d):
        new=defaultdict(F)
        for region,p in law.items():
            choices=[region&m for m in masks if 0<region&m<region]
            assert choices
            for left in choices:
                new[left]+=p/(2*len(choices))
                new[region^left]+=p/(2*len(choices))
        assert sum(new.values())==1
        law=dict(new)
        layers.append(law)
    return layers


def transform(array,up=False,inv=False):
    # Sum over subsets, or supersets, with the corresponding inverse.
    n=len(array)
    assert n&(n-1)==0
    sign=-1 if inv else 1
    i=1
    while i<n:
        for start in range(0,n,2*i):
            for k in range(start,start+i):
                if up:
                    array[k]+=sign*array[k+i]
                else:
                    array[k+i]+=sign*array[k]
        i*=2


def all_charges(d,rows,score):
    """All subset fees summed over uniform depth factors BEFORE division by d+1."""
    levels=affine_path(d,rows)
    denom=lcm(*(p.denominator for layer in levels for p in layer.values()))
    count=1<<(1<<d)
    a=[0]*count
    for layer in levels:
        for reg,p in layer.items():
            a[reg]+=int(p*denom)
    transform(a,up=True)
    scale=1<<(1<<d)
    v=[int(x*scale) for x in score]
    transform(v,inv=True)
    b=[x*y for x,y in zip(a,v,strict=True)]
    transform(b)
    return [F(x,scale*denom) for x in b]
