"""The rejecting set misses one dimension, then two."""

from testing_affine_identities_when_the_mixed_polar_has_rank_two import (
    acquire,attempt,bipartite,decide,encode,linear_chart,mixed,pfaffian,
    rank,unknown,words)
from two_by_two_minors_of_the_affine_identity_map import (
    read_signed,solve)


def augmented_base(k,count):
    T = bipartite(k)
    T = [f^T[0] if i//k!=i%k else f for i,f in enumerate(T)]
    for i in range(count):
        z = 1<<(2*k+i)
        T += [{z|1},{z|2},{z|4,z},{z|8}]
        T += [{z|(1<<(k+j))} for j in range(k)]
    return T


def marked(k,count=1):
    T = augmented_base(k,count)
    q = {0,3,4,3<<k,4<<k}
    return mixed(T,q)


def trial(k,count):
    n = 2*k+count
    F = marked(k,count)
    X = set(words(n,augmented_base(k,count)))
    Y = set(words(n,F))
    assert rank(X)==n+1 and rank(X-Y)==n+1-count
    assert len(Y)==(1<<k)+((1<<count)-1)*(1<<(k-4))
    assert not pfaffian(n,F)
    assert unknown(n,F)[0] is None and decide(n,F)[0]=="outside"
    z,stats,_ = attempt(n,F)
    assert z is None and stats[-1]==0
    word,mask = solve(n,F)
    assert (word,mask)==((4,(1<<len(F))-1) if count==1 else (None,None))
    if word is not None:
        assert word in Y
    print("marked",k,count,len(X),len(Y),stats,word,mask)

def printed_trial(sign,s):
    rows,mark = encode(9,linear_chart(9,marked(4),s),sign,s,preserve=True)
    n,F,_,_,free = acquire(rows)
    assert n==9 and not free and len(F)==25
    assert not pfaffian(n,F) and decide(n,F)[0]=="outside"
    assert unknown(n,F)[0] is None
    assert attempt(n,F)[0] is None and len(words(n,F))==17
    word,b = read_signed(rows)
    assert b==(1<<25)-1 and word[mark]==sign
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field,Selector,probe)
    probe(Field(1<<38),Selector(word,rows,sign))
    print("signed",sign,s,len(rows),mark,b)


if __name__=="__main__":
    for k,c in ((4,1),(6,1),(4,2)):
        trial(k,c)
    printed_trial(0,16)
    printed_trial(1,7)
