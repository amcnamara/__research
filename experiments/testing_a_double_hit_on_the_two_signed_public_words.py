"""All variable order and sign choices go through actual signed ternaries."""
from itertools import combinations
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from choosing_two_public_cells_after_shared_products_cancel import screen,either
from one_corrected_parity_on_all_active_dummy_pairs import data_for_forms,source
from one_public_walk_for_all_constant_correction_sizes import (
    Alphabet,Protected,Schedule,dim,pair_count,satisfied,
)


def fixture(seed,target,change):
    d = 8
    f = Alphabet(d)
    rng = Random(seed)
    polys = [[rng.randrange(d)] for _ in range(d+1+2*pair_count(d))]
    polys[7] = [1]
    # First four of eight address bits are the source bits, remaining
    # four zero. Pad the five summands without changing their total.
    R = [rng.getrandbits(5) for _ in range(d*(dim(d)+2))]
    for j in range(d):
        v = 1<<(j+1) if j<4 else 0
        for x in R[j*5:j*5+5]:
            v ^= x
        R[5*j] ^= v
    # Two low index bits on each side, one high bit suppressed.
    # Change the first high bit to the fourth address bit in one control.
    forms = data_for_forms(f,[(0,u) for u in [1,2,8 if change else 0,4,8,0]])
    for j,(a,b) in enumerate(forms):
        pos = d+1 + (j//3)*pair_count(d) + (j%3)*9
        for i in range(1,9):
            x,y = rng.randrange(f.q),rng.randrange(f.q)
            polys[pos+i] = [x,y]
            a ^= x
            b ^= y
        polys[pos] = [a,b]
    return Protected(4,source(target),d,R,polys,f,Schedule(f.q,[f.q]))


def check(seed,target,change=False):
    F = fixture(seed,target,change)
    n,H = F.full()
    p,C = rename(n,H,Random(971+seed))
    print(n,len(C),flush=True)
    active,hist = screen(n,C)
    print(seed,change,target,len(active),hist,flush=True)
    expect = {(abs(p[F.tags[i,i]]),p[F.delta[i,i]]) for i in (range(2,8) if change else range(4))}
    assert set(active)==expect
    words = [relabel(x,p) for x in F.pair(target)]
    assert satisfied(C,*words)
    live = int(words[0]!=words[1])
    choices = list(combinations(active,2))
    wins = sum(either(a,b)(words[0])^either(a,b)(words[1]) for a,b in choices)
    assert wins==live*(2*len(active)-3)
    print(int(live),wins,len(choices),sum(j<0 for i,j in active),flush=True)
    if change:
        stale = [(abs(p[F.tags[i,i]]),p[F.delta[i,i]]) for i in range(4)]
        hit = sum(either(a,b)(words[0])^either(a,b)(words[1])
                  for a,b in combinations(stale,2))
        assert hit==3
        print('old screen',hit,6)


if __name__=='__main__':
    check(728,6)
    check(2812,12)
    check(413,15)
    check(2812,12,True)
