"""Take only scrambled signed triple corners, one literal and the site count.

Positive j in a corner requests bit j = 1, negative j requests bit j = 0.
The output SAT clauses use the usual opposite convention for falsification.
"""
from dataclasses import dataclass

import numpy as np


def ordered(table):
    out = np.take_along_axis(table,np.argsort(abs(table),axis=1),axis=1)
    assert np.all(np.diff(abs(out),axis=1)>0)
    return out[np.lexsort(abs(out).T[::-1])]


def signed(index,flag):
    return np.where(flag,index,-index)


def apply(table,literals):
    return signed(table[abs(literals)],literals>0)


@dataclass
class Reading:
    clauses: tuple
    request: int
    alias: np.ndarray
    guard: int
    triangles: tuple

    def fill(self,word):
        bits = np.zeros(len(self.alias),dtype=np.int8)
        for j,v in word.items():
            bits[j]=v
        # Set all ports and helpers, then the private triangles.
        bits = bits[abs(self.alias)] ^ (self.alias<0)
        middle,lo,hi,parity = self.triangles
        active = bits[abs(middle)] == (middle>0)
        assert not np.any(active.all(axis=1))
        # The legs are in order 01,02,12. Toggle only an inactive edge.
        parity = parity.astype(np.int8)
        parity[np.arange(len(active)),np.argmin(active,axis=1)] ^= 1
        assert np.all(parity.sum(axis=1)%2==0)
        assert np.all(lo[:,0]==lo[:,1]) and np.all(hi[:,1]==hi[:,2])
        bits[lo[:,0]] = 0
        bits[hi[:,0]] = parity[:,0]
        bits[hi[:,1]] = parity[:,1]
        return bits


def unpack(n,table,request):
    """Input has no scopes, source roles, paired indices or orientations."""
    assert 0 < abs(request) <= n and table.shape[1]==3
    assert np.issubdtype(table.dtype,np.signedinteger)
    assert np.all((abs(table)>0) & (abs(table)<=n))
    rows = ordered(table)
    assert np.array_equal(abs(rows[::2]),abs(rows[1::2]))
    equal = rows[::2]==rows[1::2]
    assert np.all(equal.sum(axis=1)==1)
    trigger = rows[::2][equal]
    ends = rows[::2][~equal].reshape(-1,2)
    lo,hi = abs(ends).T
    parity = (ends[:,0]>0)==(ends[:,1]>0)
    del rows,equal,ends
    # On the simple endpoint graph distinguish paths from triangles.
    least = np.full(n+1,n+1,dtype=table.dtype)
    greatest = np.zeros(n+1,dtype=table.dtype)
    for x,y in [(lo,hi),(hi,lo)]:
        np.minimum.at(least,x,y)
        np.maximum.at(greatest,x,y)
    assert 0 not in trigger
    leaf = least==greatest
    path = leaf[lo] | leaf[hi]
    assert np.all(leaf[lo[path]] != leaf[hi[path]])
    small = np.where(leaf[lo[path]],lo[path],hi[path])
    center = np.where(leaf[lo[path]],hi[path],lo[path])
    relative = signed(center,~parity[path])
    link = np.arange(n+1,dtype=table.dtype)
    link[small]=relative
    assert np.array_equal(link[small],relative)
    # A path equality ties a helper to one signed value of its center.
    # For the negative verdict only the centers' own triggers are used.
    roots = np.bincount(center,minlength=n+1)>0
    take = ~path & roots[abs(trigger)]
    sel,d,e,f = (a[take] for a in (trigger,lo,hi,parity))
    block = np.minimum(d,least[d])
    order = np.lexsort((e,d,block))
    sel,d,e,f,block = (a[order].reshape(-1,3) for a in (sel,d,e,f,block))
    assert np.all(block==block[:,:1]) and np.all(np.diff(block[:,0])>0)
    assert np.all(d[:,0]==d[:,1]) and np.all(e[:,0]==d[:,2]) and np.all(e[:,1]==e[:,2])
    assert np.all(f.sum(axis=1)%2==1)
    assert not np.any(roots[d]|roots[e])
    # Three simultaneous triggers force an odd cycle. Read its clause.
    gate = np.bincount(abs(sel).ravel(),minlength=n+1).argmax()
    extra = (abs(sel)==gate).any(axis=1)
    deleted = sel[extra]
    g = deleted[abs(deleted)==gate]
    ports = ordered(deleted[abs(deleted)!=gate].reshape(-1,2))
    # Re-sort keeping guard signs attached.
    ports0 = deleted[abs(deleted)!=gate].reshape(-1,2)
    pairs = np.sort(abs(ports0),axis=1)
    g = g[np.lexsort(pairs.T[::-1])]
    g = g.reshape(-1,4)
    ports = ports.reshape(-1,4,2)
    assert np.all(abs(ports)==abs(ports[:,:1]))
    i,j = abs(ports[:,0,:]).T
    assert len(set(i)|set(j))==2*len(i)
    assert (len(i)*2+1)==roots.sum()
    assert np.all(roots[i]&roots[j])
    signs = (g>0)*2+(ports[:,:,0]>0)
    assert np.all(np.sort(signs,axis=1)==np.arange(4))
    same = (ports[:,:,0]>0)==(ports[:,:,1]>0)
    assert np.all(same==same[:,:1])
    # To avoid the four forbidden triples the labels must have the
    # opposite parity. Collapse each pair with its measured orientation.
    master = np.zeros(n+1,dtype=table.dtype)
    master[gate] = len(i)+1  # Give its signed helpers a real address at value zero.
    master[i] = np.arange(1,len(i)+1)
    master[j] = signed(master[i],~same[:,0])
    access = apply(master,link)
    clauses = -apply(access,sel[~extra])
    assert np.all(clauses)
    needle = int(apply(access,request))
    assert needle and abs(request) in set(i)|set(j)
    return Reading(tuple(map(tuple,clauses.tolist())),needle,access,int(gate),(sel,d,e,f))


def accepted(table,bits):
    return not np.any(np.all(bits[abs(table)]==(table>0),axis=1))
