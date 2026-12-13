"""Mixed coordinates of the five-product example with a growing set of controls."""

from receiving_every_projected_mask_on_the_signed_clauses import (
    acquire,encode,linear_chart,mixed,products)
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import units


def family(h,point=2,pairs=0):
    """The old point is forced when at least one control is on."""
    E = products()
    q = set()
    for f in E:
        q ^= f
    T = [f^q for f in E[1:]]
    if pairs%2:
        raise ValueError("use an even number of additional pairs for this output mix")
    T += [{3<<(8+2*i)} for i in range(pairs)]
    width = 8+2*pairs
    for i in range(h):
        z = 1<<(width+i)
        T += [{z|t}^({z} if point&t else set()) for t in units(width)]
    return mixed(T,q)


def signed(h,seed,sign):
    n = h+8
    return encode(n,linear_chart(n,family(h),seed),sign,seed,preserve=True)

def check_primary():
    from listing_public_filter_masks_by_projecting_the_affine_identities import (
        image_rank,masks,prepare)
    from extending_the_low_evaluations_of_a_mixed_public_filter import solve as enumerate_all
    from receiving_every_projected_mask_on_the_signed_clauses import words
    from recovering_public_patterns_for_hidden_trigger_products import (
        evaluate,guesses,solve)
    for h in (2,4,6):
        F = family(h,pairs=h)
        n = 8+3*h
        S,deps = prepare(n,F)
        target = (1<<len(F))-1
        assert not deps and image_rank(target,S)==h+2
        # Keep checking the promised pattern even if an unrelated branch succeeds.
        G = linear_chart(n,F,313)
        x,log = solve(n,G)
        assert x is not None and not any(evaluate(f,x) for f in G)
        assert any(len(P)==n-h for P,_ in guesses(n,G,{}))
        print("growing",n,len(F),61*3**h+2**h-1,h+2,x,log["algebra"])
    F = family(2)
    words64,profile = enumerate_all(10,F,64)
    assert sorted(words64)==sorted(words(10,F)) and len(words64)==64
    assert enumerate_all(10,F,63)[0] is None
    assert not masks(10,F,3)[0]
    print("complete list",profile)
    # Inactive controls leave old valid inputs even when the active slice fails.
    bad = family(2,0)
    res,log = solve(10,bad)
    assert len(words(10,bad))==61 and log["trials"][0]==(8,0,"impossible")
    assert res in words(10,bad)
    print("inactive",log["trials"])


def check_signed():
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field,Selector,packet,probe,short_print)
    from listing_public_filter_masks_by_projecting_the_affine_identities import masks
    from receiving_every_projected_mask_on_the_signed_clauses import (
        attempt,cubic,decide,unknown,words)
    from recovering_public_patterns_for_hidden_trigger_products import read
    # A matched contradiction forces x=0 while the fifth product forbids it.
    G = family(2,0)
    R = G+[G[0]^{x} for x in units(8)]
    for sign in (0,1):
        rows,_ = encode(10,linear_chart(10,R,0),sign,0,preserve=True)
        d,E,_,_,free = acquire(rows)
        assert d==10 and not free and len(rows)==3214 and len(E)==29
        assert not words(d,E) and read(rows)[0] is None
        print("inconsistent",sign,len(rows),len(E))
    q = packet()
    for h,seeds,lengths,answers in (
        (2,[0,2],[2338,1990],[12,17]),
        (3,[41,3],[3484,3201],[40,238]),
        (4,[34,93],[4965,5641],[134,241])):
        for sign,seed in enumerate(seeds):
            rows,mark = signed(h,seed,sign)
            assert len(rows)==lengths[sign]
            n,G,_,_,free = acquire(rows)
            assert not free and n==h+8 and len(G)==5+8*h
            truth = words(n,G)
            assert len(truth)==(1<<h)+60
            assert decide(n,G)[0]=="outside" and unknown(n,G)[0] is None
            assert attempt(n,G)[0] is None and not cubic(n,G)
            assert not masks(n,G,2)[0]
            word,log = read(rows)
            assert log["primary"]==answers[sign] and log["primary"] in truth
            assert word and word[mark]==sign and log["trials"][-1][0]==8
            print("signed",h,sign,len(rows),mark,log["primary"],log["trials"])
            probe(Field(1<<38),Selector(word,rows,sign))
            if h==4:
                short_print(q,sign,word[mark])
                print("shortened lift costs",270336,306240+sign*2)


if __name__=="__main__":
    check_primary()
    check_signed()
