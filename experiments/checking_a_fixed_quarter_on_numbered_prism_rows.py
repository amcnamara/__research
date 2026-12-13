"""One predetermined quarter of the shortened dense print at both signs.

This two-axis example uses the shorter Hadamard first alphabet. Scalar
extraction enumerates all its four vectors to evaluate the correlation test.
Numerical guarantees for a full-size order-twenty print are separate.
"""

from random import Random

import numpy as np

from check_both_verified_words_at_one_more_wrong_prism_chain import (
    checked_pair, dense_word, half, image, packet)
from check_rank_two_t_masks_on_actual_paired_addresses import affine_candidates
from finding_a_selector_in_centered_point_fibers import exceeds
from reading_a_public_pair_from_counts_on_incident_lines import point_set


def fixed_quarter(a):
    # One rule, independent of the target or marked sign.
    mask = list(a.encode(tuple(int(i==8) for i in range(16))))
    candidates = [i for i,x in enumerate(mask) if i%4 and not x]
    Random(4).shuffle(candidates)
    assert sum(mask)==216
    for i in candidates[:1024-sum(mask)]:
        mask[i] = 1
    assert sum(mask)*4==a.width
    return tuple(mask)


def shortlist(a,counts):
    points = point_set(a,counts)
    assert points is not None
    for col in range(4):
        bits = points[col::4]
        k = sum(bits)
        if k in (0,4):
            continue
        for v in range(4):
            score = sum((k-4*x)*(-1)**((h&v).bit_count()%2)
                        for h,x in enumerate(bits))
            if exceeds(score,4**2*k*(4-k)):
                yield v


def proposal(m,f,rows,sigma,counts):
    a = f.affine
    for v in sorted(set(shortlist(a,counts))):
        rank_one = a.outer.words[v if v&1 else 0,v if v&2 else 0]
        raw = a.encode(rank_one)
        if not np.array_equal(image(rows,dense_word(m,raw)),sigma):
            continue
        s = image(rows,half(m,{i for i,x in enumerate(raw) if x}))
        answer,left,right,costs = checked_pair(m,f,rows,sigma,s)
        if answer:
            return v,left[0]^right[0],costs
    return None


def test():
    a,f,m,rows = packet()
    mask = fixed_quarter(a)
    counts = [sum(mask[i:i+16]) for i in range(0,a.width,16)]
    points = point_set(a,counts)
    assert [i for i,x in enumerate(points) if x]==[8]
    assert set(shortlist(a,counts))=={2,3}
    candidates = {tuple(v) for v in f.candidates(mask)}
    assert candidates=={a.outer.words[0,0]}
    print("mask, retained point, ordinary candidates",sum(mask),8,len(candidates))
    for target in ((0,2),(3,3),(2,3)):
        word = a.encode(a.outer.words[target])
        sigma = image(rows,dense_word(m,word))
        assert sigma.any()
        column_mask = sum(b<<i for i,b in enumerate(mask))
        normalized = list(affine_candidates(m,bytes(sigma)))
        assert len(normalized)==2
        # The predecoder lists only zero. Its zero split fails on the right.
        assert min(w.bit_count() for w in normalized)*m.k > m.t
        miss = sorted((w&~column_mask).bit_count() for w in normalized)
        assert miss[0]>0
        # Replaying direct half-chain guesses requires at least this many
        # ones on the *other* arm, independent of all padding choices.
        other = m.k//2*sum(mask)+m.k*miss[0]
        assert other>m.t
        print("target, off-mask misses, direct other-arm floor",
              target,miss,other,flush=True)
        answer = proposal(m,f,rows,sigma,counts)
        print("count-only proposal",answer,flush=True)
        if target==(2,3):
            assert answer is None
        else:
            assert answer is not None and answer[0]==target[1]
            assert answer[2][0]==270336 and answer[2][1] in (306240,306242)


if __name__=="__main__":
    test()
