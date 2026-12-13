"""The receiving call gets the sorted shuffled rows, shuffled address and mark only."""

import numpy as np
from check_two_shore_relabellings_of_a_protected_regular_bit import (
    MiniDecoder,cube,read,read_bit,rows_of,scramble,small_layout,syndrome)
from reading_the_repeated_tensor_incidence_on_two_permuted_shores import small_read
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular,TernaryLift


def produce():
    """Change basis without changing the old one-dimensional kernel."""
    m,ker = small_layout()
    x = [i for i in range(64) if ker>>i&1]
    assert len(x)==18 and not {0,4,50}.intersection(x)
    h = [1<<i for i in range(64) if i not in x and i not in (4,50)]
    h += [(1<<x[0])|(1<<i)|1 for i in x[1:]]
    h += [(1<<32)-1,(1<<64)-(1<<25)]
    # One new dense check fixes each of the two releases 4 and 50.
    assert len(h)==63 and all((w&ker).bit_count()%2==0 for w in h)
    return ExactRegular(TernaryLift(64,h,m.c.offset,0),m.triples),ker


def control():
    m,_ = small_layout()
    incoming,mark,ri,ci = scramble(rows_of(m),m.marker,3199)
    rhs = bytearray(m.size)
    stats = {}
    assert small_read(incoming,rhs,mark,stats) is None
    assert stats["paths"]==[]
    print("sparse control, no orientation",stats,flush=True)
    incoming[6,1] = incoming[6,2]
    assert small_read(incoming,rhs,mark,{}) is None


def main():
    control()
    m,ker = produce()
    assert m.size==9063856 and m.k==133292 and m.t==1132982 and 18*m.k>2*m.t
    rows = rows_of(m)
    print("N, budget, k, fixed, rep",m.size,m.t,m.k,m.fixed,m.c.rep,flush=True)
    delta = np.frombuffer(m.lift(ker),dtype=np.uint8)
    assert delta[m.marker]==1 and not any(syndrome(rows,delta))
    for flip in (0,1):
        incoming,mark,ri,ci = scramble(rows,m.marker,81113+flip)
        bits = np.frombuffer(m.lift(cube(2,3)),dtype=np.uint8)
        bits[m.marker] ^= flip
        per = (m.k//512)*flip
        if per:
            # The same set of layers on every column keeps the ordered
            # reference comparison small. All three slots are perturbed.
            bits[m.fixed:m.finish].reshape(16,m.k,3)[:,3:3+per,:] ^= 1
        weight = int(bits.sum())
        assert weight<=m.t and int((bits^delta).sum())>m.t
        canonical = syndrome(rows,bits)
        word = np.empty_like(bits)
        word[ci] = bits
        address = syndrome(incoming,word)
        assert np.array_equal(np.frombuffer(address,dtype=np.uint8),
                              np.frombuffer(canonical,dtype=np.uint8)[ri])
        expected = int(word[mark])
        assert expected==1-flip
        assert read(incoming,address,mark,{}) is None
        stats = {}
        got = small_read(incoming,address,mark,stats)
        print("flip, weight, read, stats",flip,weight,got,stats,flush=True)
        assert got==expected and stats["paths"]==[32,32,39,39]
        assert stats["orders"]==8 and stats["valid"]>=1
        assert stats["minority"]==48*per
        ordered = read(rows,canonical,m.marker,{})
        nonlinear = read_bit(m,canonical,MiniDecoder(2),{})
        print("with full layout, affine, nonlinear",ordered,nonlinear,flush=True)
        assert ordered==nonlinear==expected
        del incoming,ri,ci


if __name__=="__main__":
    main()
