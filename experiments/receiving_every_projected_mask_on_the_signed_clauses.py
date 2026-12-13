"""Signed controls with actual filter calls for every mask in the list."""

from listing_public_filter_masks_by_projecting_the_affine_identities import (
    hits, indexbits, masks, read)
from testing_two_minors_on_mixed_public_equations import (
    acquire, attempt, decide, encode, linear_chart, marked, mixed, rank,
    unknown, words)
from hidden_binary_literals_in_a_public_quadratic_span import product
from reading_switch_witnesses_at_the_actual_public_address_rows import (
    Field, Selector, packet, probe, short_print)
from separating_a_public_filter_by_cubic_pfaffian_consequences import (
    masks as cubic)
from two_by_two_minors_of_the_affine_identity_map import candidates


def products():
    T = [{3<<i} for i in range(0,8,2)]
    a,b = 28,158
    q = product(a,b)^{0}^{1<<i for i in indexbits(a^b)}
    F = mixed(T,q)
    X = set(words(8,T))
    Y = set(words(8,F))
    R = X-Y
    plane = {x for x in range(256)
             if not ((x&a).bit_count()%2 or (x&b).bit_count()%2)}
    assert (len(X),len(Y),len(R),rank(R))==(81,61,20,7)
    assert R<=plane and not Y&plane and len(plane)==64
    assert not cubic(8,F)
    return F


def check(n,F,seed,sign,small):
    rows,mark = encode(n,linear_chart(n,F,seed),sign,seed,preserve=True)
    d,G,_,_,free = acquire(rows)
    assert d==n and not free and len(G)==len(F)
    assert decide(n,G)[0]=="outside" and unknown(n,G)[0] is None
    assert attempt(n,G)[0] is None and not candidates(n,G)
    assert not masks(n,G,1)[0]
    word,C,log = read(rows)
    target = (1<<len(F))-1
    received = list(hits(n,G,C))
    truth = words(n,G)
    assert word and word[mark]==sign and C[-1]==target
    assert len(received)==1 and received[0][0]==target and received[0][1] in truth
    if n==8:
        assert len(C)==5 and len(truth)==61
        assert (len(rows),received[0][1])==[(352,2),(348,25)][sign]
    else:
        assert len(C)==1 and len(truth)==19 and len(rows)==[3586,2678][sign]
    print("rows, bit, marker, masks, log, hits",len(rows),sign,mark,C,log,received,flush=True)
    probe(Field(1<<38),Selector(word,rows,sign))
    short_print(small,sign,word[mark])
    print("shortened lift costs",270336,306240+sign*2,flush=True)


if __name__=="__main__":
    small = packet()
    for sign in (0,1):
        check(8,products(),sign,sign,small)
        check(10,marked(4,2),[5,37][sign],sign,small)
