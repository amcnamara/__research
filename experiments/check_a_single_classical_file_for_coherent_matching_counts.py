"""One classical noisy file supplies all the queried gates on the small law."""
from collections import Counter
from itertools import product
from random import Random

from check_every_small_affine_pin_on_a_diluted_prism_cut import flats
from check_high_order_marker_marginals_on_linear_prism_colors import (
    connect, enumerate_piece, piece as fixed,
)
from noisy_parity_file_for_exact_affine_matching_counts import (
    collapse, count_law, parity, pad, query, rounded_cell,
)
from nonzero_multiplicity_on_the_hidden_matching_boundary import piece
from check_measured_examples_at_every_small_matching_cut_address import equations


def example_file(rng, n, secret, N):
    rows = []
    for _ in range(N):
        x = rng.getrandbits(n)
        bit = parity(secret,x)^(rng.randrange(3)==0)
        rows.append(pad(n,x,bit,rng.getrandbits(n)))
    return rows


def empirical(file, m, S, v):
    h = good = 0
    for x in S:
        good += file[x^v,0]
        h += file[x^v,0]+file[x^v,1]
    return rounded_cell(len(S),0 in S,h,good)


def coherent_cells():
    rng=Random(17595)
    m=4
    spaces=flats(m)
    counts=Counter()
    for secret in range(4):
        a=12+secret
        rows=example_file(rng,2,secret,12288)
        file=Counter(rows)
        for v in range(4):
            d=parity(a,v)
            answers={S:empirical(file,m,S,v) for S in spaces}
            assert all(answers[S]==count_law(m,a,d,S,0,0,None)[0] for S in spaces)
            counts["cells"]+=len(answers)
            for S in spaces:
                for l in range(1<<m):
                    zero=frozenset(x for x in S if not parity(x,l))
                    first,second=answers[zero],answers[S-zero]
                    expected=count_law(m,a,d,S,l,0,None)
                    assert (first,second)==expected
                    counts["names"]+=1
                    for off,flip in product((0,1,None),range(2)):
                        r,s=(second,first) if flip else (first,second)
                        ans=(r+int(off==0)) | ((s+int(off==1))<<6)
                        # Compute the XOR action on a nonzero value and undo it.
                        y=rng.getrandbits(12)
                        z=y^ans
                        u,w = expected[::-1] if flip else expected
                        assert (z^ans)==y and (z^y)==((u+(off==0))|((w+(off==1))<<6))
                        counts["XOR"]+=1
            tests=[frozenset(),frozenset({0}),frozenset({9}),
                   frozenset(range(16)),frozenset(range(0,16,2))]
            for S in tests:
                pins=equations(S,m)
                for l in (0,1,6):
                    assert query(m,pins,v,rows,l,1,0)==count_law(m,a,d,S,l,1,0)
                    counts["raw"]+=1
    print("One common classical table per secret", counts, flush=True)


def sparse_failure():
    # No input row happens to visit the zero data cell. The same rounded
    # answer at an empty empirical cell cannot serve both live zero masses.
    rows = example_file(Random(77598),64,(1<<63)+9,50000)
    zero = tuple((1<<i,0) for i in range(64))
    tail = ((1<<64)-1)<<64
    assert all(y&((1<<64)-1) for y,_ in rows)
    # The large marked cell fixes the 64 old bits to zero and asks
    # whether parity on the known ones in the second half is zero.
    values=[query(128,zero,v,rows,tail,0,None)[0] for v in (0,1)]
    target=[(1<<64)-1,(1<<63)-1]
    assert values==[target[1]]*2
    print("Rank 64 plus one parity, raw answers and true values",values,target,flush=True)


def physical():
    left,h=fixed(4,None)
    prior=enumerate_piece(left,h)
    file=Counter(example_file(Random(845),2,1,12288))
    count=0
    for v in (0,1):
        right,holes=piece(4,13,v,0)
        assert h==holes
        words=enumerate_piece(right,h)
        data,split=connect(left,right,h)
        assert len(data)==7614
        assert len(words)==24
        true=Counter()
        for port,word in words:
            cut=tuple(right.parts()[2][j][0] for j in h)
            got=sum((word>>(x-1)&1)<<j for j,x in enumerate(cut))
            assert got==port
            true[got]+=1
        assert true[0]==1 and true[1]==1-v
        for S in flats(4):
            assert empirical(file,4,S,v)==sum(true[1+2*x] for x in S)
            count+=1
        assert Counter(collapse(y) for y,_ in words)==Counter(
            {x:1+int(parity(13,x)==v) for x in range(16)})
        sums=[0,0]
        for (p,x),(q,y) in product(prior,words):
            root=x | (y<<(9*left.m))
            actual=all(sum((root>>(j-1))&1 for j in row)==1 for row in split.rows)
            assert actual==(p==q)
            if actual:
                lift=split.lift(root)
                assert lift>>3&1==p and split.decode(lift)==root
                sums[p]+=1
        assert sums==[1,2-2*v]
        print("Numbered m support d, labelled edges, live zero, paired totals",
              4,13,v,len(data),true[1],sums,flush=True)
    print("All physical cell replies",count)


if __name__=="__main__":
    coherent_cells()
    sparse_failure()
    physical()
