"""A signed address product of depth two and its linearity control."""
from itertools import combinations
from random import Random

from a_single_guard_behind_the_entire_public_address import (
    ALL, ATOM, AFFINE, SYMBOLS, affine, group, loss, read as literal,
)
from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from following_products_to_the_first_active_public_address import read
from forced_public_choices_in_two_activation_halves import ternary
from one_corrected_parity_on_all_active_dummy_pairs import (
    Alphabet, Protected, Schedule, data_for_forms, dim, pair_count,
    satisfied, source,
)
from recovering_a_witness_from_an_unsigned_public_duration import product_gate,parity_gate
from removing_hidden_products_and_periods_of_the_public_diagonal import reduced
from testing_unequal_private_dimensions_on_two_signed_words import B,CORE


# First four bits are the private word. 5..7 are markers. 8..10 are
# their XORs with the first three names. 11 and 12 are products.
def prefix(target,u,guard):
    assert guard or (u==target&7)
    return (target | (((target&7)^u)<<4) | (u<<7) |
            (int(u&3==3)<<10) | (int(u==7)<<11))


def body(target,seed):
    rng = Random(seed)
    n,d,g = 64,4,13
    H = source(target) + list(group(g))
    for i in range(3):
        H.extend(ternary((g,-(5+i)),n))
        H.extend(parity_gate((1+i,5+i,8+i),0,n))
    H.extend(product_gate(11,8,9,n))
    H.extend(product_gate(12,10,11,n))
    for j in range(g+B,n+1):
        H.extend(ternary((-j,),n))
    basic = prefix(target,target&7,False)
    assert satisfied(H,basic,basic)
    R = [rng.getrandbits(65) for _ in range(16)]
    for j,t in enumerate((8,9,10,12)):
        a = 1<<t
        for i in range(4):
            a ^= R[4*j+i]
        R[4*j] ^= a
    F = Alphabet(d)
    C = [(1,0)]*4+[(0,0)]*(1+2*pair_count(d))
    # Both indices come from shared equality tests. All share
    # coefficients are present. Randomize all but the dependent one.
    for j,m in enumerate((1,2,4,10)):
        width = 2*(dim(d)+1)+1
        pos = 5+(j//2)*pair_count(d)+(j%2)*width
        r,s = 0,m
        for h in range(1,width):
            a,b = C[pos+h] = rng.getrandbits(1),rng.getrandbits(4)
            r ^= a
            s ^= b
        C[pos] = (r,s)
    return Protected(n,H,d,R,data_for_forms(F,C),F,Schedule(F.q,[F.q]))


def check(seed=218,target=15):
    F = body(target,seed)
    n,H = F.full()
    p,C = rename(n,H,Random(seed+3))
    truth = tuple(relabel(x,p) for x in F.pair(prefix(target,target&7,False)))
    assert satisfied(C,*truth)
    certs = [read(n,C,j) for j in (0,1,None)]
    for c in certs:
        print(len(c.loops),c.rank,c.gates,c.probes,sorted(c.changed),flush=True)
    assert [len(c.changed) for c in certs]==[7,6,4]
    assert [c.answer is not None for c in certs]==[False,False,True]
    assert [c.gates for c in certs]==[0,1,2]
    answer = certs[-1].answer
    assert answer(truth[0])^answer(truth[1])==(truth[0]!=truth[1])
    fault = {loss(ATOM,c) for c in CORE}
    for trio in combinations(range(6),3):
        face = sum(1<<v for v in range(64) if all(v>>j&1==0 for j in range(6) if j not in trio))
        assert sum((f&face).bit_count()%2 for f in fault)==1
    assert len(fault)==20 and all(any(f>>j&1 for f in fault) for j in range(64))
    projected = []
    costs = live = 0
    for u in range(8):
        x = prefix(target,u,True)
        v = [0]*(n+1)
        for j in range(12):
            v[j+1] = ALL*((x>>j)&1)
        for j,b in enumerate(SYMBOLS):
            v[13+j] = affine(b)
        for i,(op,args) in F.ops.items():
            if op=='fix':
                v[i] = ALL*args[0]
            elif op=='copy':
                v[i] = literal(v,args[0])
            else:
                a,b = (literal(v,q) for q in args)
                v[i] = a^b if op=='xor' else a&b
        assert all(a in AFFINE for a in v)
        projected.append(sum((literal(v,t)&1)<<j for j,t in enumerate(F.addr)))
        labels = []
        for side in (0,1):
            for pair,t in F.tags.items():
                v[t] = literal(v,F.base[pair])^(side*literal(v,F.delta[pair]))
            a = [0]*(n+1)
            word = bytearray((n+7)//8)
            for j in range(1,n+1):
                h = abs(p[j])
                a[h] = v[j] ^ (ALL*int(p[j]<0))
                word[(h-1)//8] |= (a[h]&1)<<((h-1)%8)
            losses = [r for c in C if (r:=loss(a,c))]
            assert len(losses)==20 and set(losses)==fault
            labels.append(int.from_bytes(word,'little'))
            costs += len(C)
        live += int(labels[0]!=labels[1])
        assert answer(labels[0])^answer(labels[1])==(labels[0]!=labels[1])
    assert len(reduced(4,[v^projected[0] for v in projected]))==4
    print(n,len(C),costs,projected,live,int(truth[0]!=truth[1]),flush=True)


if __name__=='__main__':
    check()
    check(5163,13)
