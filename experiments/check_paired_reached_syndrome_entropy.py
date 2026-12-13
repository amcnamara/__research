"""Price arbitrary short representatives on the two signed regular printers."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import (
    check_kernel, rows_of, syndrome,
)
from check_inner_product_in_one_marked_regular_prism_coordinate import cube, small_layout
from check_majority_on_uniform_reached_regular_syndromes import exponent
from check_near_uniform_protected_syndromes_by_affine_sampling import pack
from check_one_uniform_caller_at_the_affine_prism_cut import image, schedules
from check_packets_of_translated_protected_sat_syndromes import as_array, extended_layout
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def intersection(n, t, d):
    return sum(comb(d,i)*sum(comb(n-d,j) for j in range(t-max(i,d-i)+1))
               for i in range(d+1))


def short_cubes():
    total = 0
    for n in range(1,13):
        for t in range(n//2+1):
            ball = schedules(n,t)
            for d in range(n+1):
                z = (1 << d)-1
                hits = [a for a in ball if (a^z).bit_count() <= t]
                charged = intersection(n,t,d)
                assert len(hits) == charged
                assert bool(hits) == (d <= 2*t)
                if hits:
                    j = t-(d+1)//2
                    assert comb(d,d//2)*comb(n-d,j) <= charged
                    assert charged <= (1 << d)*sum(comb(n-d,r) for r in range(j+1))
                if d:
                    assert charged <= previous
                previous = charged
                total += len(ball)
    print("explicit ball comparisons",total)


def smallest():
    rows = [11,38,76,25,52,224,208,131]
    assert all(x.bit_count()==3 for x in rows)
    assert all(image(rows, 1 << i).bit_count()==3 for i in range(8))
    assert [x for x in range(256) if not image(rows,x)] == [0,201]
    reached = {image(rows,x) for x in schedules(8,1)}
    obs = Counter()
    for z in range(256):
        s = image(rows,z)
        d = min(z.bit_count(), (z^201).bit_count())
        count = len(reached & {x^s for x in reached})
        assert intersection(8,1,d) <= count <= 2*intersection(8,1,d)
        obs[d,count] += 1
    assert obs[0,9] == 2 and obs[2,4] == 6 and obs[2,2] == 44
    print("distance and actual overlap on all 256 differences", sorted(obs.items()))


def dense_costs():
    for den in (8,10,100,1000,10**6):
        d,m,_,_ = parameters(123,F(1,den))
        a = F(63,128)**d
        eta = F(m,2**d)
        rho = F(63,64)*m*a/(1+2*(m-1)*a)
        lo,hi = exponent(F(1),rho)[0],exponent(F(1),eta)[1]
        assert 0 < lo <= hi < 1/den
        if den == 100:
            assert F("0.0002650981") < lo and hi < F("0.0003694404")
        print("order, dense floors and ceiling, limiting loss interval",
              d, float(rho), float(eta), float(lo),float(hi))
    # The old cubic construction compresses a positive fraction of pairs.
    lo,_ = exponent(F(679,680),F(16,17)*F(63,128)**3)
    assert lo-F(1,2048) > F(81,1000)
    print("old cubic finite lower",float(lo-F(1,2048)))


def exact_amplification():
    # Direct comparison on all F4^1 symbol words. Test the hitting
    # estimate including the ordered zero direction and hash roots.
    f = Field(4)
    cases = 0
    for words in product(range(4),repeat=4):
        if not any(words):
            continue
        p = F(sum(x!=0 for x in words),4)
        for m in range(1,5):
            hits = []
            for x,y in product(range(4),repeat=2):
                hits.append(sum(words[j]!=0 for j, in f.sample((x,),(y,),m)))
            assert F(sum(hits),16) == m*p
            assert F(sum(c*c for c in hits),16) == m*p*(1+(m-1)*p)
            out = f.word(1,m,lambda z:words[z[0]])
            lower = m*p/(1+(m-1)*p)*(1-F(m-1,4))/2
            assert 0 < lower <= F(sum(out),len(out)) <= m*p/2
            cases += 1
    print("nonzero affine word tests", cases)


def sampled_layout():
    f = Field(4)
    gen = lambda z: f.word(2,2,z)
    odd = gen(lambda _:1)
    pos = [j for j,b in enumerate(odd) if b]
    checks = [1 << j for j,b in enumerate(odd) if not b]
    checks += [(1 << j) | (1 << i) for j,i in zip(pos,pos[1:])]
    b = len(odd)
    # Every position is pinned or belongs to the one equality chain.
    assert len(checks) == b-1
    model = ExactRegular(TernaryLift(b,checks,1 << pos[0],0), f.triples(b))
    physical = extended_layout(model,512,F(3,8))
    return physical, pack(odd), [pack(gen(lambda z: int(z==(0,1-h)))) for h in (0,1)]


def count_layout(layout, odd, words, cubic=False):
    M = rows_of(layout)
    out = layout.size
    g = layout.groups
    n = out-g
    tail = out-layout.finish
    t = layout.t
    z0 = as_array(layout.lift(odd))
    if cubic:
        assert np.array_equal(z0,check_kernel(layout,M))
    assert int(z0.sum()) > 2*t and z0[layout.marker] and not any(syndrome(M,z0))
    # Explicit kernel variation: toggle EVERY free pair and, where
    # possible, all three nonempty period-three cyclic pads.
    free = np.zeros(out,dtype=np.uint8)
    start = 2*layout.c.unpadded
    free[start:layout.fixed].reshape(-1,5)[:,3:] = 1
    assert free.sum()==2*g and not any(syndrome(M,free))
    pads = [np.zeros(out,dtype=np.uint8)]
    if tail%3 == 0:
        for i in range(3):
            pad = np.zeros(out,dtype=np.uint8)
            pad[layout.finish:] = (np.arange(tail)%3 != i)
            assert not any(syndrome(M,pad))
            pads.append(pad)
    dim = 1+2*int(tail%3==0)
    assert len(pads)*2 == 1 << dim
    print("checks, t, pair count, residual dimension, odd weight",
          out,t,g,dim,int(z0.sum()))
    for beta,w in enumerate(words):
        v = as_array(layout.lift(w))
        target = syndrome(M,v)
        assert any(target) and v[layout.marker]==beta
        assert not v[start:layout.fixed].any() and not v[layout.finish:].any()
        lifts = [s ^ pad for s in (v, v^z0) for pad in pads]
        assert all(syndrome(M,s)==target for s in lifts)
        assert all((s ^ free).sum() == 2*g+s.sum() for s in lifts)
        d = min(int(s.sum()) for s in lifts)
        assert d==int(v.sum()) <= t
        # Extremal-shell representative with different costs on both
        # sides allowed. Use the first available outside positions.
        keep = np.ones(out,dtype=bool)
        keep[start+4:layout.fixed:5] = False
        assert keep.sum()==n
        x = np.zeros(out,dtype=np.uint8)
        x[np.flatnonzero(v)[:d//2]] = 1
        x[np.flatnonzero(keep & (v==0))[:t-(d+1)//2]] = 1
        y = x^v
        assert max(x.sum(),y.sum())==t
        assert syndrome(M,x^free)==syndrome(M,x)
        assert syndrome(M,x^y)==target
        lo,hi = exponent(F(n,out),F(d,n))
        lo -= F(2*dim+n.bit_length(),out)
        hi += F(dim+3*(n+1).bit_length(),out)
        assert 0 < lo < hi
        print("mark, shift weight, extremal weights, loss per physical position",
              beta,d,int(x.sum()),int(y.sum()),float(lo),float(hi))


if __name__=="__main__":
    short_cubes()
    smallest()
    dense_costs()
    exact_amplification()
    layout, odd = small_layout()
    count_layout(layout,odd,[cube(2,1),cube(2,3)],True)
    count_layout(*sampled_layout())
