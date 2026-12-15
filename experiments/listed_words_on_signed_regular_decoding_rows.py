"""Exact contraction and all-survivor controls on signed activation layouts."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_bucket_occupancy_for_regular_triples import make
from listing_one_hot_survivors_at_a_fixed_binary_width import (
    chart, collect, cost, parity, public_list, query, rotate, works,
)
from one_hot_hashes_at_a_given_right_side import public_rows


def rank_test(n, B):
    for d in range(B+1):
        H = tuple(1 << i if i < d else 0 for i in range(B))
        acc = sum((-1)**sum(parity(h & r) for i,h in enumerate(H) if c >> i & 1)
                  for c in range(1 << B) for r in range(1 << n))
        assert acc == 1 << (B+n-d)
    result = []
    for odd in (0,1):
        right = wrong = 0
        for c, r in product(range(1 << B),range(1 << n)):
            if odd ^ ((c & 1)*parity(r)):
                continue
            right += 1
            wrong += c == 0
        assert right == (3-2*odd) << (B+n-2) and wrong == (1-odd) << n
        result.append((right,wrong))
    print("rank 0 through",B,"gate correct/wrong",result,"of",1 << (B+n))


def oracle(rows, preferred):
    # Severe bias on a fixed finite control. Not a proposed asymptotic decoder.
    if parity(rows[0] >> 1) or not works(rows,preferred):
        return None
    return preferred


def exact_one_block():
    p, W = make(1)
    blocks, flip = chart(p)
    B, n = 2, 3
    M = len(W)
    lam = F(M,1 << B)
    headers = 1 << ((n+1)*B)
    preferred = flip ^ 1
    q = 4 << (B+n)
    # Four equiprobable digits, with overflow assigned to zero rotation.
    counts = Counter()
    old = exact = fails_u = fails_p = 0
    calls = 0
    for rows in product(range(1 << (n+1)), repeat=B):
        valid = [x for x in W if works(rows,x)]
        old += int(oracle(rows,preferred) is not None)
        hit = Counter()
        for digit, c, r in product((0,1,2,0), range(1 << B), range(1 << n)):
            for g in (0,1):
                altered = query(rows,blocks,flip,digit,[(c >> i) & 1 for i in range(B)],(r,),g)
                calls += 1
                y = oracle(altered,preferred)
                if y is not None:
                    x = rotate(y ^ flip,blocks,digit,True) ^ flip
                    counts["accepted changed"] += 1
                    if x not in valid:
                        counts["rejected stale"] += 1
                    elif g == parity(r & x):
                        hit[x] += 1
                    else:
                        assert c == 0
                        counts["wrong redundant"] += 1
        # A batch of two guesses can only return one word here, and every
        # redundant hit also has the correct guess. Exact union via inclusion-exclusion.
        for x in valid:
            scale = 2 if x == preferred else 1
            expected = (1 if parity(rows[0] >> 1) else 3)*scale
            assert F(hit[x],q) == F(expected,16)
        exact += sum(hit.values())
        miss = F()
        for subset in range(1,1 << len(valid)):
            one = sum(hit[x] for i,x in enumerate(valid) if subset >> i & 1)
            miss += (-1)**(subset.bit_count()+1)*F(q-one,q)**64
        assert 0 <= miss <= 1
        fails_u += miss/headers
        fails_p += miss*len(valid)/headers/lam
    assert F(old,headers)/lam == F(1,2*M) == F(exact,headers*q)/lam
    print("one-block calls",calls,dict(counts),"failure after 64 rounds U/P",
          float(fails_u),float(fails_p))


def signed(k):
    p, W = make(k)
    M = len(W)
    B = M.bit_length()-1
    blocks, flip = chart(p)
    preferred = flip ^ sum(1 << block[0] for block in blocks)
    epsilon = F(1, 2*M)
    A = tuple((2 << block[0]) | ((preferred >> block[0]) & 1)
              for block in blocks[:-1])+(0,0)
    assert B == len(A) and oracle(A,preferred) is None
    expected = [x for x in W if works(A,x)]
    assert len(expected) == 3
    rank_test(p.names,B)
    rng = Random(5706+k)
    mask = 1 << (3*k-2)
    calls = 0
    core = public_rows(p,None,(0,)*p.prefix)[0][p.mark:]
    blank = (0,)*(p.q-1-B)

    def numbered(pair):
        nonlocal calls
        pins = tuple(a-1 for i,a,_ in pair[0][:p.prefix])
        received = tuple(sum(pins[2*p.width_bits+j*(p.names+1)+bit] << bit
                             for bit in range(p.names+1)) for j in range(B))
        assert pins == p.history(B,4,received+blank,0,0)
        for b,trial in enumerate(pair):
            assert trial[:p.mark] == tuple((i,t+1,t+1) for i,t in enumerate((*pins,b)))
            assert trial[p.mark:] == core
        calls += 1
        return oracle(received,preferred)

    for z in (0,1):
        target = p.history(B,6,A+blank,mask,z)
        got = public_list(p.names,public_rows(p,None,target),numbered,
                          epsilon,F(1,8),rng,caps=(1,256))
        assert [x for x,bit,word in got] == expected
        for x, bit, word in got:
            assert bit == (z ^ parity(p.field.tag(x,p.t) & mask))
            assert word[:p.mark] == target+(bit,)
        print(k,z,[(x,bit) for x,bit,word in got])
    assert calls == 1024
    dead = A[:-1]+(1,)
    assert collect(p,dead,lambda rows: oracle(rows,preferred),1,256,rng) == []
    full = (0,)*B
    assert collect(p,full,lambda rows: oracle(rows,preferred),1,512,rng) == W
    # The stated asymptotic budget at this intentionally weak success level.
    L, reps = cost(M,B,epsilon,F(1,8))
    lam = F(M,1 << B)
    err = F(4,4**L)/epsilon+F(1,2**int(reps*epsilon/4))
    assert err*(1+lam) <= F(1,64)
    print("numbered calls",calls,"full size",M,"proof caps",L,reps,(1 << L)*reps)


if __name__ == "__main__":
    exact_one_block()
    signed(2)
    signed(3)
