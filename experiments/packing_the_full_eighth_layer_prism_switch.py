"""Materialize all paired/singleton contacts, including the full eighth layer.

Right pairs are the three complementary pairs within each consecutive
triple, exactly as in CycleContacts. No compact encoding in the reduction.
"""
from hashlib import sha256

import networkx as nx
import numpy as np

from keeping_the_paths_away_from_the_prism_marker import EXP,sectors,system


def wired(v,d=8,p=EXP,m=40):
    # Tree labels in breadth first order. Vertex i has children 5i+2,...,5i+6.
    n=(5**(d+1)-1)//2
    leaves=2*5**d
    stop=6+3*(leaves+m)
    base=stop+3*(n-2)
    first=base+30*m
    aux=first+3*(p-1)
    assert aux+6*p<2**31
    sig=np.full(aux+6*p,-1,dtype=np.int32)
    sig[3:stop:3]=np.arange(3,stop,3)
    sig[stop:first:3]=np.arange(stop,first,3)

    # Actual position of each tree vertex in the closed edge to its parent.
    incoming=stop+3*np.arange(-2,n-2,dtype=np.int32)+2
    incoming[:2]=(4,5)
    def link(a,b):
        sig[a]=b+3-2*(b%3)
    for k in range(5):
        here=stop+3*(np.arange(n-leaves,dtype=np.int32)*5+k)+1
        if k==0:
            link(incoming[:n-leaves],here)
        else:
            link(here-3,here)
    link(here,incoming[:n-leaves])
    touch=8+3*np.arange(leaves,dtype=np.int32)
    link(touch,incoming[-leaves:])
    link(incoming[-leaves:],touch)

    # Preserve the insertion order of system() in the received generator.
    signal=nx.Graph(nx.complete_bipartite_graph(2,5).edges())
    for i in range(m):
        ids={a:[] for a in signal}
        ids[v].append(8+3*(leaves+i))
        for j,(x,y) in enumerate(signal.edges()):
            ids[x].append(base+30*i+3*j+1)
            ids[y].append(base+30*i+3*j+2)
        for r in ids.values():
            for a,b in zip(r,r[1:]+r[:1]):
                link(a,b)

    starts=np.r_[np.array([0],dtype=np.int32),np.arange(first,aux,3,dtype=np.int32)]
    y=np.arange(aux,len(sig),6,dtype=np.int32)
    sig[starts]=np.roll(starts,-1)+1
    sig[stop-2]=sig[0]
    sig[0]=8
    sig[7:stop-2:3]=np.arange(11,stop,3)
    sig[y],sig[y+3]=y,y+3
    sig[starts+1],sig[y+1],sig[y+4],sig[y+2]=y+2,y+5,y+1,starts
    sig[starts+2],sig[y+5]=y+4,starts+2
    assert sig.min()==0 and sig.max()==len(sig)-1 and np.all(np.bincount(sig)==1)
    # Only a self-opposite request can stay within its triangle.
    pos=np.arange(len(sig),dtype=np.int32)
    assert np.all((sig//3!=pos//3)|(sig==pos))
    assert np.count_nonzero(pos==sig)==len(sig)//3-p
    return sig,starts,incoming


def verify(v,d,p,m):
    s,A,I=wired(v,d,p,m)
    leaves=2*5**d
    small=d==1
    if small:
        h=system(nx.complete_bipartite_graph(2,5),v,[1]*p,depth=d,copies=m)
        assert np.array_equal(s,h.sigma)
    for active in (0,1):
        for root in (-1,0,1):
            bits=np.zeros(len(s),dtype=np.uint8)
            if active:
                bits[A]=1
                bits[7:6+3*(leaves+m):3]=1
                # A nonconstant legal suffix pattern.
                bits[len(s)-6*p+5::12]=1
            elif d>1:
                bits[8:6+3*leaves:3]=1
                bits[I[-leaves:]]=1
            if root>=0:
                bits[4+root]=1
                bits[6+3*(leaves+m)+1+15*root:6+3*(leaves+m)+16+15*root:3]=1
            cover=bits.reshape(-1,3)
            occupied=cover.sum(axis=1,dtype=np.int16)
            assert np.all(occupied<=1)
            assert np.all(bits<=occupied[s//3]-bits[s])
            assert occupied[1]-bits[3]==int(root>=0)
            if small:
                h.selection(set(np.flatnonzero(bits)))
    # K(2,5) has 35 independent sets. Its left/right root vacancy is 33/35 or 19/35.
    (a,b),(c,e)=sectors(d,5)
    zero=a*a*35**m+(c*c*(33 if v==0 else 19)**m << p)
    one=2*(a*b*35**m+(c*e*(33 if v==0 else 19)**m << p))
    digest=sha256(s.astype('<i4',copy=False)).hexdigest()
    print("height,p,m,v,flags,digest,XOR",d,p,m,v,len(s),digest,one/(zero+one),flush=True)
    return one,zero+one,s


if __name__=="__main__":
    for i in (0,2):
        for p in (1,3):
            verify(i,1,p,2)
    x,y,hi=verify(2,8,EXP,40)
    a,b,lo=verify(0,8,EXP,40)
    assert (x*b-a*y)*100000>50015*y*b
    assert len(hi)==len(lo)==11161806
    assert np.count_nonzero(hi!=lo)==120
