"""An incidence-preserving swap and the obstruction from badly aligned taps."""
from random import Random
from sys import argv

import numpy as np

from check_disconnected_transitivity_on_the_permuted_regular_bit import (
    small_layout,cube,ExactRegular,TernaryLift,rows_of,syndrome,scramble)
from interpolating_a_prescribed_tensor_at_the_forced_ranks import (
    fixed_cells,partial_orders,read,by_positions)
from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import path


STARTS = (22,38,54)
OUTSIDE = [a+j for a in STARTS for j in range(4)]
CORE = [i for i in range(64) if i not in OUTSIDE]
OFFSET = (1<<26)^1


def draw(rng,kernel):
    """A basis on the core, then one row per remaining position."""
    basis = {}
    h = []

    def insert(indices):
        v = w = sum(1<<i for i in indices)
        if (v&kernel).bit_count()%2:
            return
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
            h.append(w)

    insert(CORE)
    while len(h)<len(CORE)-1:
        insert(rng.sample(CORE,rng.choice((4,5))))
    for j in OUTSIDE:
        a = j-(j-22)%4
        p = {a-2,a-1,j,a+4,a+5}
        if sum((kernel>>i)&1 for i in p)%2:
            p.add(29)
        insert(p)
    assert len(h)==63
    return h


def build(h):
    return ExactRegular(TernaryLift(64,h,OFFSET,0),
                        [(i,i+16,i+32) for i in range(16,32)])


def swap(a,x,y,size):
    assert x+size<=y
    a[x:x+size],a[y:y+size] = a[y:y+size].copy(),a[x:x+size].copy()


def mapping(m):
    """Return old-to-new column and check positions, including all tap groups."""
    c = m.c
    col = np.arange(m.size,dtype=np.int32)
    row = col.copy()
    n,r,l = c.unpadded,c.rep,len(c.core)
    gap = r-1
    assert r%3==1
    assert all(len(x)==3 for x in c.core[:-64*gap])
    where = np.arange(3*m.groups,dtype=np.int32)
    # Equalities within original and mirror.
    for j in (0,1):
        for a in STARTS:
            swap(col,j*n+r*a,j*n+r*(a+3),r)
            b = (j+1)*l-64*gap
            swap(row,b+gap*a,b+gap*(a+3),gap)
            b = j*64*gap
            swap(where,b+gap*a,b+gap*(a+3),gap)
    # All ties between the copies and at the repetition ends.
    degree = m.degree
    loads = [sum(3-d for d in degree[i*r:(i+1)*r])+int(i>=16) for i in range(64)]
    for a in STARTS:
        assert loads[a:a+4]==[r+2]*4
        p = sum(loads[:a])
        swap(row,2*l+p,2*l+p+3*(r+2),r+2)
        b = 2*64*gap+p
        assert b%3==0
        swap(where,b,b+3*(r+2),r+2)
    first = m.fixed+2*len(m.triples)
    # Taps arrive in groups of three. Verify the entire induced permutation.
    grouped = where.reshape(-1,3)
    assert np.all(grouped%3==np.arange(3))
    assert np.all(grouped//3==grouped[:,:1]//3)
    tgt = grouped[:,0]//3
    col[2*n:m.fixed] = (2*n+5*tgt[:,None]+np.arange(5)).ravel()
    row[first-4*m.groups:first] = (first-4*m.groups+4*tgt[:,None]+np.arange(4)).ravel()
    for order,b,d in ((col,m.fixed,3*m.k),(row,first,3*m.k-2)):
        swap(order,b+6*d,b+9*d,d)
    assert np.array_equal(row[row],np.arange(m.size,dtype=np.int32))
    assert np.array_equal(col[col],np.arange(m.size,dtype=np.int32))
    assert col[m.marker]==m.marker
    return col,row


def check():
    _,ker = small_layout()
    rng = Random(33414)
    for j in range(40):
        h = draw(rng,ker)
        if j==0:
            bad = build(h)
    m = build(h)
    degree = bad.c.rep-1
    where = np.arange(64*degree,dtype=np.int32)
    for a in STARTS:
        swap(where,a*degree,(a+3)*degree,degree)
    groups = where[:(len(where)//3)*3].reshape(-1,3)//3
    broken = int(np.sum(groups.min(axis=1)!=groups.max(axis=1)))
    assert broken>0
    print("failed equality grouping",bad.c.rep,broken,flush=True)
    pi = list(range(64))
    for a in STARTS:
        pi[a],pi[a+3] = pi[a+3],pi[a]
    ordered = [[i for i in range(64) if b>>i&1] for b in h]
    changed = [[pi[i] for i in s] for s in ordered]
    assert all(s==sorted(s) for s in changed)
    g = [sum(1<<i for i in s) for s in changed]
    assert g!=h
    for w in [ker,*(cube(2,j) for j in range(4))]:
        assert all(((w>>i)^(w>>pi[i]))&1==0 for i in range(64))
    alt = build(g)
    assert (m.size,m.marker)==(alt.size,alt.marker)
    for sets in (ordered,changed):
        pp = [path(p) for p in sets]
        known = fixed_cells(*next(partial_orders(pp,set(range(64)))))
        assert all(i in known for i in (21,26,29,42))
        assert not set(known)&set(OUTSIDE)
        pool = {j:(2*((ker>>j)&1)+(cube(2,3)>>j&1),0) for j in range(16,64)}
        assert by_positions(pp,set(range(64)),pool,m.k,3,{})==1
    col,row = mapping(m)
    rows = rows_of(m)
    also = rows_of(alt)
    for i in range(0,len(rows),250000):
        q = slice(i,i+250000)
        assert np.array_equal(np.sort(col[rows[q]],axis=1),np.sort(also[row[q]],axis=1))
    del also
    bits = np.frombuffer(m.lift(cube(2,3)),dtype=np.uint8)
    mapped = np.frombuffer(alt.lift(cube(2,3)),dtype=np.uint8)
    for sign in (0,1):
        bits[m.marker] = mapped[m.marker] = sign
        assert np.array_equal(bits,mapped[col])
        assert int(bits.sum())<=m.t and 18*m.k>2*m.t
    delta = np.frombuffer(m.lift(ker),dtype=np.uint8)
    assert delta[m.marker] and not any(syndrome(rows,delta))
    print("N, t, R, k, tap groups, moved columns and checks",m.size,m.t,m.c.rep,m.k,
          m.groups,int(np.count_nonzero(col!=np.arange(m.size))),
          int(np.count_nonzero(row!=np.arange(m.size))),flush=True)
    if "receive" in argv:
        incoming,p,ri,ci = scramble(rows,m.marker,161955)
        del rows,col,row
        word = np.empty_like(bits)
        word[ci] = bits
        stats = {}
        assert read(incoming,syndrome(incoming,word),p,stats)==1
        print("blind chart",stats,flush=True)


if __name__=="__main__":
    check()
