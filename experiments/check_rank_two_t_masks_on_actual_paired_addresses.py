"""Uniform affine masks from public rows only on a shortened control.

The row space on this particular small control admits one free dense bit.
A bounded elimination recovers the placement. This does not assume a
prescribed address or a supplied normalized representative.
"""

import numpy as np

from verifying_a_public_pair_without_a_supplied_lift import (
    BinaryLists, Field, FieldAnchors, LinearForms, SmallTable,
    audit, layout, reader, rows_of, syndrome, xor)


def affine_candidates(model, sigma):
    """Read dense repeated positions in the public layout, without a lift."""
    c = model.c
    h = len(c.core)-len(c.running)-(c.rep-1)*c.size
    if len(sigma)!=model.size or h<1:
        return
    # Normalization prints the same RHS at the two cores and zero elsewhere.
    n = len(c.core)
    if sigma[:n]!=sigma[n:2*n] or any(sigma[2*n:]) or any(sigma[h-1:n]):
        return
    rows = []
    for j in range(h-1):
        r = c.core[j]
        if len(r)>2 or any(i>=c.base for i in r):
            return
        rows.append((sum(1<<(i//c.rep) for i in r),int(sigma[j])))
    for i in model.omitted:
        rows.append((1<<i,0))
    for triple in model.triples:
        rows.append((sum(1<<i for i in triple),0))
    pivots = {}
    for row,y in rows:
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row,y
                break
            r,z = pivots[j]
            row ^= r
            y ^= z
        else:
            if y:
                return
    free = [i for i in range(c.size) if i not in pivots]
    if len(free)>model.size.bit_length()-1:
        return
    for a in range(1<<len(free)):
        w = sum(1<<i for j,i in enumerate(free) if a>>j&1)
        for j,(mask,y) in sorted(pivots.items()):
            w |= (((w&mask).bit_count()^y)&1)<<j
        yield w


def placement(model, rows, sigma, which):
    valid = []
    for word in affine_candidates(model,sigma):
        e = np.frombuffer(model.lift(word),dtype=np.uint8)
        if syndrome(rows,e)==sigma:
            valid.append((int(e.sum()),word,e))
    print("public normalized lift costs",sorted(j for j,_,_ in valid),flush=True)
    choices = sorted((z for z in valid if z[0]<=2*model.t),key=lambda p:p[:2])
    if which>=len(choices):
        return None
    j,w,e = choices[which]
    # Both entire cores, all layers on active chains, a balanced number
    # of spare fair sites in every inactive chain. All taps fixed at zero.
    live,cold = [],[]
    for i,triple in enumerate(model.triples):
        for a,x in enumerate(triple):
            (live if w>>x&1 else cold).append(model.fixed+3*model.k*i+a)
    cut = 2*model.t-2*model.c.unpadded-model.k*len(live)
    assert 0<=cut<model.k*len(cold)
    q,r = divmod(cut,len(cold))
    mask = np.zeros(model.size,dtype=np.uint8)
    mask[:2*model.c.unpadded] = 1
    for i,x in enumerate(cold):
        mask[x:x+3*(q+int(i<r)):3] = 1
    for x in live:
        mask[x:x+3*model.k:3] = 1
    indices = np.flatnonzero(mask)
    assert len(indices)==2*model.t and np.array_equal(mask&e,e)
    # All independent circulant and tap differences are outside the mask.
    # Check every remaining possible homogeneous direction.
    v = list(affine_candidates(model,bytes(model.size)))
    assert v and all(u==0 or any(not w>>i&1 and u>>i&1
                                for i in range(model.c.size)) for u in v)
    assert q+1<model.k
    print("affine rank, full chains, other lengths",len(indices),len(live),q,q+1,flush=True)
    return indices,e


def propose(model,decoder,rows,sigma,rng,which=0,clock=24):
    chosen = placement(model,rows,sigma,which)
    if chosen is None:
        return None
    indices,e = chosen
    for trial in range(1,clock+1):
        x = np.zeros(model.size,dtype=np.uint8)
        x[indices] = rng.integers(2,size=len(indices),dtype=np.uint8)
        y = x^e
        if max(int(x.sum()),int(y.sum()))>model.t:
            continue
        s = syndrome(rows,x)
        assert syndrome(rows,y)==xor(s,sigma)
        print("eligible trial, proposal weights",trial,int(x.sum()),int(y.sum()),flush=True)
        ok,left,right = audit(model,decoder,rows,sigma,s)
        if ok:
            return s,left[0]^right[0]
    return None


def main():
    outer = SmallTable()
    a = reader.AffineDecoder(Field(4),2,2,outer)
    dec = FieldAnchors(a,BinaryLists(LinearForms(4),1),list(range(4)),2,3)
    model = layout(a.encode(outer.words[1,2]))
    rows = rows_of(model)
    print("N,t",model.size,model.t)
    for i,label in enumerate(((0,1),(1,1),(2,3))):
        dense = a.encode(outer.words[label])
        sigma = syndrome(rows,np.frombuffer(model.lift(sum(b<<j for j,b in enumerate(dense))),
                                           dtype=np.uint8))
        print("shortened target",label,flush=True)
        got = propose(model,dec,rows,sigma,np.random.default_rng(4132+i))
        if i<2:
            assert got is not None and got[1]==0
            if i==1:
                # Two normalized lifts below 2t in this shortened control.
                # Each reached endpoint is protected but their differences
                # need not have the same sign for different addresses.
                alt = propose(model,dec,rows,sigma,np.random.default_rng(4133),which=1)
                assert alt is not None and alt[1]==1 and alt[0]!=got[0]
        else:
            assert got is None


if __name__=="__main__":
    main()
