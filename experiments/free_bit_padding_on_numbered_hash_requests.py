"""Row operations, exact shifted laws and the signed public reader on all three routes."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_bucket_occupancy_for_regular_triples import make
from choosing_a_hash_for_signed_three_way_choices import (
    binary_rank, compile_nor, cube, lift_nor, onehot, verify,
)
from eliminating_free_bits_on_the_binary_activation_source import (
    cheap, extend_hash, fill, public_answer, split, works,
)
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from one_hot_hashes_at_a_given_right_side import public_rows


def image_rank(images):
    basis = {}
    for v in images:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


def exhaust():
    # Every old request, two fresh rows and all three free-column patterns.
    old, W = make(1)
    f = 2
    all_words = [x+(z << 3) for x in W for z in range(4)]
    totals = Counter()
    seen = bytearray(1 << 18)
    for free in product(range(4),repeat=3):
        for original, a, b in product(range(16),repeat=3):
            data = extend_hash((original,),3,f,free,(a,b))
            key = sum(row << (6*i) for i,row in enumerate(data))
            assert not seen[key]
            seen[key] = 1
            mat,piv,_ = split(data,range(3,5))
            r = len(piv)
            assert mat[r] == original
            survivors = [x for x in all_words if works(data,x)]
            projected = [x for x in W if works(mat[r:],x)]
            assert len(survivors) == len(projected) << (2-r)
            assert all(fill(mat,piv,x) in survivors for x in projected)
            totals[r,"cells"] += 1
            if not survivors:
                continue
            # Uniform cell chooses the first full word. Among all plant
            # incidences exactly one match survives in each experiment.
            out = survivors[0]
            full = sum(y == out for y in survivors)
            core = sum(y == out % 8 for y in W if works((original,),y))
            assert full == core == 1
            totals[r,"live"] += 1
    assert all(seen)
    print("bijection",len(seen),sorted(totals.items()))


def layers(W,n,q):
    M = len(W)
    actions = set(sum(1 << i for i,x in enumerate(W) if works((a,),x))
                  for a in range(1 << (n+1)))
    assert len(actions) == 1 << (2*(n//3)+1)
    states = Counter({(1 << M)-1:1})
    for j in range(q):
        yield j, states, len(actions)**j
        if j+1 == q:
            return
        nxt = Counter()
        for S,c in states.items():
            for action in actions:
                nxt[S & action] += c
        states = nxt


def flat(m,h,d):
    # Probability of the exact solution flat, translated to zero, in h dimensions.
    if m < h-d:
        return F(0)
    val = F(1, 1 << (m*(d+1)))
    for i in range(h-d):
        val *= 1-F(1 << i,1 << m)
    return val


def law(k,p,W,f):
    n, M = 3*k,len(W)
    q = p.q
    tags = [[p.field.tag(x | (z << n),p.t) for z in range(1 << f)] for x in W]
    ranks = {}
    if f:
        assert f == 2
        # Every rank-one equation on the free pair, including the old offset.
        for form in range(1,4):
            for row in range(1 << (n+1)):
                assert image_rank(t for x,block in zip(W,tags) for z,t in enumerate(block)
                                  if parity(z & form) == parity(row & (2*x+1))) == 2*M
        assert 2*p.t >= M
    else:
        assert image_rank(t[0] for t in tags) == M

    def forced(S,r):
        if r or not f:
            return F(2, 1 << (S.bit_count() << (f-r)))
        if S not in ranks:
            ranks[S] = image_rank(t for i,block in enumerate(tags) if S >> i & 1 for t in block)
        return F(2,1 << ranks[S])

    probabilities = {}
    for m,states,den in layers(W,n,q):
        dead = F(states[0],den)
        for r in range(f+1):
            force = sum(c*forced(S,r) for S,c in states.items() if S)/den
            probabilities[m,r] = dead, force
    count = Counter((u if v >= 4 else 0) for u,v in product(range(q),repeat=2))
    all_forced = low = high = F(0)
    for B in range(q):
        t = 1 << B
        ranks_d = {0:1} if f == 0 else {0:1, 1:3*(t-1), 2:(t-1)*(t-2)}
        assert sum(ranks_d.values()) == 1 << (B*f)
        total_dead = total_p = F(0)
        for r,c in ranks_d.items():
            if not c:
                continue
            m = B-r
            dead, force = probabilities[m,r]
            pr = F(c,1 << (B*f))
            total_p += pr*force
            total_dead += pr*dead
            if m <= 1:
                low += count[B]*pr*force
            elif f-r <= 1:
                # The affine relaxation has a point or a line of solutions
                # in the 2k old directions, plus f-r free coordinates.
                small = M*flat(m,2*k,0)*F(2,1 << (1 << (f-r)))
                if f == r:
                    small += flat(m,2*k,1)*(M*((1 << (2*k))-M)+F(M*(M-1),4))
                assert small <= force
                high += count[B]*pr*small
        all_forced += count[B]*total_p
        if B == f+M.bit_length()-1:
            if f:
                assert Counter(len(split([d << 1 for d in rows],range(f))[1])
                               for rows in product(range(4),repeat=B)) == ranks_d
            print("k,f,B, rank counts, dead, forced",k,f,B,ranks_d,total_dead,total_p)
            print("full rank conditional",probabilities[B-f,f])
    print("forced, low and high fractions at limit one",
          float(all_forced/q**2),float(low/all_forced),float(high/all_forced),
          "rank of all tags",image_rank(t for row in tags for t in row))
    assert 0 < low+high < all_forced


def physical(k,p,W):
    f=2
    n=3*k
    all_words = [x | (z << n) for z in range(4) for x in W]
    rng = Random(305+k)
    H=len(W).bit_length()-1
    experiments=[]
    # Low and high shortcuts, a decline, and a forced answer changed by the padding.
    x=W[0] | (3 << n)
    pins=[(2 << j) | (x >> j & 1) for j in range(n+f)]
    experiments.append((pins[-2:],"few rows",1))
    experiments.append((pins,"few directions",1))
    experiments.append(((0,)*(H+f),"decline",1))
    for r in range(3):
        D=[1 << j for j in range(r)]+[0]*(H+f-r)
        rows=extend_hash(tuple(pins[:H]),n,f,D,(0,)*f)
        experiments.append((rows,"few blocks",k))
    experiments.append(([1],"few rows",1))
    for rows, route, limit in experiments:
        mask=1 << (n+2)
        expected=[y for y in all_words if works(rows,y)]
        for z in (0,1):
            h=p.history(len(rows),5,list(rows)+[0]*(p.q-1-len(rows)),mask,z)
            trials=public_rows(p,None,h)
            mode,bit,receipt=public_answer(p.names,trials,limit,rng)
            assert mode == route
            if receipt:
                y,full=receipt
                assert y in expected and full[:p.mark] == h+(bit,)
                assert bit == z ^ parity(p.field.tag(y,p.t) & mask)
                if route == "few directions":
                    assert bit != z ^ parity(p.field.tag(W[0],p.t) & mask)
            else:
                assert route == "decline" or not expected
    counts=Counter()
    for B in range(p.q):
        for _ in range(24):
            rows=[rng.getrandbits(p.names+1) for _ in range(B)]
            good={y for y in all_words if works(rows,y)}
            for limit in (1,k):
                mode,w=cheap(p,rows,limit)
                counts[mode]+=1
                if mode!="decline":
                    assert w in good if good else w is None
    print("public", p.n,p.prefix,len(p.base),2*len(experiments),dict(counts))


def path_control():
    # This is a supplied matrix, deliberately not drawn from the mean law.
    blocks, old, _ = compile_nor(2, [(0,1)])
    k,n = len(blocks), 3*len(blocks)
    assert (k,len(old)) == (6,9)
    rows = extend_hash([r << 1 for r in old], n, 2, [1,2]+[0]*9, [0,0])
    assert len(rows) == (4*3**k).bit_length()-1
    assert binary_rank([r >> 1 for r in rows]+[7 << (3*i) for i in range(k)]) == 17
    live = [x | (u << n) for x in onehot(k) for u in range(4)
            if works(rows,x | (u << n))]
    assert len(live) == 1 and lift_nor(2,[(0,1)],0,blocks) == (1,live[0])
    p = HashBody(n+2,cube(k,0))
    assert cheap(p,rows,1) == ("decline",None)
    assert cheap(p,rows,3) == ("few directions",live[0])
    for z in (0,1):
        history = p.history(len(rows),4,list(rows)+[0]*(p.q-1-len(rows)),2,z)
        b = z ^ parity(p.field.tag(live[0],p.t) & 2)
        arms = public_rows(p,None,history)
        assert verify(p,history,b,arms[b],p.complete(history,b,live))
        assert not verify(p,history,1-b,arms[1-b],p.complete(history,1-b,live))
        del arms
    print("independent path, unique word, two signs",p.n,p.prefix,len(p.base),live[0])


if __name__=="__main__":
    path_control()
    exhaust()
    for size in (2,3):
        old, words = make(size)
        law(size,old,words,0)
        extended=HashBody(3*size+2,old.source)
        law(size,extended,words,2)
        physical(size,extended,words)
