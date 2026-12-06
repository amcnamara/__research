"""Array implementation of the signed-ring readout for exact-five, densely numbered controls."""

from dataclasses import dataclass
from itertools import permutations

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, maximum_bipartite_matching


I = np.int32
HOLES = tuple(tuple(j for j in range(8) if h>>j&1) for h in range(256))


def signed_rows(sites,corners):
    corners = np.asarray(corners,dtype=I)
    return sites*(1-2*((corners[...,None]>>np.arange(3,dtype=I))&1))


def print_ring_array(rows):
    rows = np.asarray(rows,dtype=I)
    clauses = len(rows)
    index = np.arange(rows.size,dtype=I)
    first = 4*index+1
    raw = np.empty((20*clauses,3),dtype=I)
    body = raw[:14*clauses].reshape(clauses,14,3)
    for slot in range(3):
        x = first[slot::3]
        sites = x[:,None]+np.arange(3,dtype=I)
        for k,(positive,negative) in enumerate(zip((1,4,5),(1,5,7))):
            body[:,3*slot+k] = signed_rows(sites,np.where(rows[:,slot]>0,positive,negative))
    nominees = (first+2).reshape(-1,3)
    for j,h in enumerate((0,7)):
        body[:,9+j] = signed_rows(nominees,h)
    for j,h in enumerate((1,3,5)):
        body[:,11+j] = signed_rows(nominees+1,h)
    variables = np.abs(rows.ravel())
    order = np.argsort(variables,kind="stable").reshape(-1,5)
    assert np.all(variables[order]==variables[order[:,:1]])
    following = np.empty(rows.size,dtype=I)
    following[order] = np.roll(order,-1,axis=1)
    sites = np.stack((first+1,first[following],first+3),axis=1)
    for j,h in enumerate((1,5)):
        raw[14*clauses+j::2] = signed_rows(sites,h)
    return raw


def hide_raw_array(raw,seed):
    rng = np.random.default_rng(seed)
    n = int(np.max(np.abs(raw)))
    names = np.arange(n+1,dtype=I)
    rng.shuffle(names[1:])
    names *= 1-2*rng.integers(0,2,dtype=I,size=n+1)
    slots = np.array(list(permutations(range(3))),dtype=I)
    for start in range(0,len(raw),131072):
        block = raw[start:start+131072]
        order = slots[rng.integers(0,6,size=len(block))]
        block[:] = np.take_along_axis(names[np.abs(block)]*np.sign(block),order,axis=1)
    return raw[rng.permutation(len(raw))]


def grouped_scopes(raw):
    scopes = np.empty_like(raw)
    corners = np.empty(len(raw),dtype=np.uint8)
    for start in range(0,len(raw),131072):
        block = raw[start:start+131072]
        s = slice(start,start+len(block))
        ordered = np.take_along_axis(block,np.argsort(np.abs(block),axis=1),axis=1)
        scopes[s] = np.abs(ordered)
        corners[s] = 1<<np.sum((ordered<0)*[1,2,4],axis=1)
    assert np.all(scopes[:,0]>0) and np.all(scopes[:,1:]>scopes[:,:-1])
    order = np.lexsort(tuple(scopes[:,j] for j in (2,1,0)))
    scopes = scopes[order]
    starts = np.r_[0,np.flatnonzero(np.any(scopes[1:]!=scopes[:-1],axis=1))+1]
    masks = np.bitwise_or.reduceat(corners[order],starts)
    counts = np.diff(starts,append=len(raw))
    assert np.array_equal(counts,np.array([len(h) for h in HOLES])[masks])
    assert np.all((counts==2)|(counts==3))
    return scopes[starts],masks,counts


def position(scopes,sites):
    same = scopes==sites[:,None]
    assert np.all(same.sum(axis=1)==1)
    return same.argmax(axis=1)


@dataclass
class CompactRing:
    old: np.ndarray
    x: np.ndarray
    y: np.ndarray
    z: np.ndarray
    flip_x: np.ndarray
    flip_y: np.ndarray
    flip_z: np.ndarray
    fillers: np.ndarray
    fill_bits: np.ndarray
    scopes: np.ndarray
    masks: np.ndarray
    high: np.ndarray
    low: np.ndarray

    def extend(self,parent):
        value = parent[np.abs(self.old)]
        truth = value^(self.old<0)
        pick = truth.argmax(axis=1)
        nominee = (np.arange(3)==pick[:,None])&truth
        word = np.zeros(len(self.low),dtype=np.uint8)
        word[self.x] = value^self.flip_x
        word[self.y] = value^self.flip_y
        word[self.z] = nominee^self.flip_z
        word[self.fillers] = (self.fill_bits[:,None]>>np.arange(3))&1
        return word,np.flatnonzero(~np.any(truth,axis=1))


def read_raw_array(raw):
    """Read the same sorted-nominee, signed-parent and minimum-filler choices as read_ring."""
    s,h,n = grouped_scopes(raw)
    size = int(s.max())
    located = []
    for count in (2,3):
        ids = np.flatnonzero(n==count).astype(I)
        names = s[ids].ravel()
        assert len(names)==size and np.all(np.bincount(names,minlength=size+1)[1:]==1)
        where = np.full(size+1,-1,dtype=I)
        where[names] = np.repeat(ids,3)
        located.append(where)
    low,high = located
    delta = np.array([v[0]^v[1] if len(v)==2 else 0 for v in HOLES])[h]
    assert np.all(np.isin(delta,[0,1,2,4,7]))
    nom_id = np.flatnonzero(delta==7)
    z_rows = s[nom_id]
    z = z_rows.ravel()
    link_ids = np.flatnonzero((n==2)&(delta!=7))
    spare = np.full(len(s),-1,dtype=I)
    spare[link_ids] = s[link_ids,np.array([-1,0,1,-1,2])[delta[link_ids]]]
    fill_ids = np.unique(high[spare[link_ids]])
    active_ids = high[z]
    active = s[active_ids]
    other = active[active!=z[:,None]].reshape(-1,2)
    candidates = high[spare[low[other]]].reshape(-1,3,2)
    candidates_per_first = candidates[:,0,:]
    # Intersection of the three pairs of neighboring fillers gives all legal matching edges.
    present = np.all(np.any(candidates[:,:,:,None]==candidates_per_first[:,None,None,:],axis=2),axis=1)
    rr,col = np.nonzero(present)
    cc = np.searchsorted(fill_ids,candidates_per_first[rr,col])
    adjacency = csr_matrix((np.ones(len(rr),dtype=np.int8),(rr,cc)),shape=(len(z_rows),len(fill_ids)))
    match = maximum_bipartite_matching(adjacency,perm_type="column")
    assert len(z_rows)==len(fill_ids) and np.all(match>=0)
    owner = np.argsort(match)
    extra = cc!=match[rr]
    change = csr_matrix((np.ones(extra.sum(),dtype=np.int8),(rr[extra],owner[cc[extra]])),
                        shape=adjacency.shape)
    if connected_components(change,directed=True,connection="strong",return_labels=False)!=len(match):
        raise ValueError("the compact control requires a unique clause-to-filler matching")
    assigned = fill_ids[match]
    owns = candidates.reshape(-1,2)==np.repeat(assigned,3)[:,None]
    assert np.all(owns.sum(axis=1)==1)
    y,x = other[owns],other[~owns]
    px,py,pz = (position(active,v) for v in (x,y,z))
    favored = np.array([[int(sum((v>>j)&1 for v in values)<=1) for j in range(3)]
                        for values in HOLES],dtype=I)
    masks = h[active_ids]
    fx,fy,fz = favored[masks,px],favored[masks,py]^1,favored[masks,pz]
    def observed(bit):
        return ((fx^(bit&1))<<px)|((fy^((bit>>1)&1))<<py)|((fz^(bit>>2))<<pz)
    positive = (masks & (1<<observed(4)))!=0
    expected = (1<<observed(1))|(1<<observed(5))|(1<<np.where(positive,observed(4),observed(7)))
    assert np.array_equal(expected,masks)
    flip_z = fz.reshape(-1,3)
    corner = (flip_z*[1,2,4]).sum(axis=1)
    assert np.array_equal(h[nom_id],(1<<corner)|(1<<(corner^7)))
    after = np.full(len(s),-1,dtype=I)
    after[low[x]] = np.arange(len(x),dtype=I)
    following = after[low[y]]
    assert np.all(following>=0) and np.all(np.bincount(following,minlength=len(z))==1)
    links = s[low[y]]
    py_link = position(links,y)
    px_link = position(links,x[following])
    pt = 3-py_link-px_link
    linked = ((1^fy)<<py_link)|(fx[following]<<px_link)
    assert np.array_equal(h[low[y]],(1<<linked)|(1<<(linked|(1<<pt))))
    order = np.arange(len(z),dtype=I)
    smallest = z.copy()
    cursor = order
    for _ in range(4):
        cursor = following[cursor]
        assert np.all(cursor!=order)
        smallest = np.minimum(smallest,z[cursor])
    assert np.array_equal(following[cursor],order)
    _,parent = np.unique(smallest,return_inverse=True)
    old = ((parent.astype(I)+1)*np.where(positive,1,-1)).reshape(-1,3)
    free = np.array([next((v for v in range(8) if v not in values),0) for values in HOLES],dtype=I)
    return CompactRing(old,x.reshape(-1,3),y.reshape(-1,3),z_rows,fx.reshape(-1,3),fy.reshape(-1,3),
                       flip_z,s[assigned],free[h[assigned]],s,h,high,low)


def literal_array_loss(rows,word):
    result = 0
    for start in range(0,len(rows),131072):
        block = rows[start:start+131072]
        satisfied = word[np.abs(block)]^(block<0)
        result += int(np.count_nonzero(~np.any(satisfied,axis=1)))
    return result
