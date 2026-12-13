"""Price the certified template comparison on the old full 1,130,296-site input.

The forward permutation supplies a certificate *only* for the granted
bounded-valence isomorphism comparison. It is checked by every incidence.
"""
from itertools import product

import numpy as np
from check_prescribed_cubic_moments_from_written_matrix_rows import (
    cube,MiniDecoder,read,read_bit,rows_of,small_layout,syndrome)


def scramble(rows,mark,seed):
    n = len(rows)
    rng = np.random.default_rng(seed)
    pc = rng.permutation(n).astype(np.int32)
    pr = rng.permutation(n).astype(np.int32)
    # Put the mark inside the earlier reader's legal prefix.
    i = int(np.flatnonzero(pc==1)[0])
    pc[mark],pc[i] = pc[i],pc[mark]
    actual = np.sort(pc[rows[pr]],axis=1)
    return actual,int(pc[mark]),pr,pc


def restore(rows,address,mark,model,canonical,pr,pc):
    # The candidate maps are the granted isomorphism. Neither knows the RHS.
    n = len(rows)
    if len(canonical)!=n or len(address)!=n or pc[model.marker]!=mark:
        raise ValueError("invalid template")
    for order in (pr,pc):
        if not np.array_equal(np.sort(order),np.arange(n)):
            raise ValueError("invalid bijection")
    if not np.array_equal(rows,np.sort(pc[canonical[pr]],axis=1)):
        raise ValueError("altered incidence")
    true = np.empty(n,dtype=np.uint8)
    true[pr] = np.frombuffer(address,dtype=np.uint8)
    return bytearray(true)


def main():
    model,kernel = small_layout()
    rows = rows_of(model)
    actual,p,ri,ci = scramble(rows,model.marker,88717)
    assert p==1 and model.t==141287
    for far,flip in product(range(2),repeat=2):
        if far:
            # The nonlinear reader covers this point where the chart refuses.
            bits = np.zeros(model.size,dtype=np.uint8)
            active = np.frombuffer(model.lift(kernel),dtype=np.uint8)[model.fixed:model.finish]
            target = bits[model.fixed:model.finish].reshape(-1,model.k,3)
            for i,j in np.argwhere(active.reshape(-1,model.k,3)[:,0,:])[:10]:
                target[i,:model.t//10,j] = 1
        else:
            bits = np.frombuffer(model.lift(cube(2,3)),dtype=np.uint8)
        bits[model.marker] ^= flip
        word = np.empty_like(bits)
        word[ci] = bits
        address = syndrome(actual,word)
        assert int(word.sum())<=model.t
        expected = int(word[p])
        assert expected==1^far^flip
        assert read(actual,address,p,{}) is None
        canon = restore(actual,address,p,model,rows,ri,ci)
        assert syndrome(rows,bits)==canon
        ordered = read(rows,canon,model.marker,{})
        assert ordered==(None if far else expected)
        nonlinear = read_bit(model,canon,MiniDecoder(2),{})
        assert nonlinear==expected
        print("far, flip, weight, shuffled, ordered, nonlinear",far,flip,int(word.sum()),
              None,ordered,nonlinear,flush=True)
    # A bijection without the actual incidence data is insufficient.
    ri[0],ri[1] = ri[1],ri[0]
    try:
        restore(actual,address,p,model,rows,ri,ci)
    except ValueError:
        pass
    else:
        raise AssertionError("corrupted row order accepted")


if __name__=="__main__":
    main()
