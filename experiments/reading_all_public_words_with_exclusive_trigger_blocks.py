"""The filter has high affine identity rank. Enumerate all its accepted words."""

from extending_the_low_evaluations_of_a_mixed_public_filter import (
    acquire, read, saturated, units)
from listing_public_filter_masks_by_projecting_the_affine_identities import (
    image_rank, prepare)
from receiving_every_projected_mask_on_the_signed_clauses import (
    Field, Selector, encode, linear_chart, packet, probe, products, short_print)
from surviving_public_selector_monomials import avoid, macaulay
from testing_affine_identities_when_the_mixed_polar_has_rank_two import words
from testing_public_signed_triples_without_a_complete_border import polar


def clusters(width,count):
    """Each nonzero block forces the same old assignment, and at most one is on."""
    if width<2 or count<2:
        raise ValueError("the dense basis uses two disjoint cross pairs")
    E = products()
    q = set()
    for f in E:
        q ^= f
    T = [f^q for f in E[1:]]
    zs = [1<<(8+i) for i in range(width*count)]
    for i,a in enumerate(zs):
        T.extend([{a|b}^({a} if b==2 else set()) for b in units(8)])
        T.extend([{a|b} for j,b in enumerate(zs[:i]) if j//width<i//width])
    anchor = q^{zs[0]|zs[width],zs[1]|zs[width+1]}
    for g in T[:4]:
        anchor ^= g
    return [anchor]+[g^anchor for g in T]


def true_count(width,count):
    return 61+count*((1<<width)-1)

def case(count,sign,tiny):
    n = 8+2*count
    F = clusters(2,count)
    cap = true_count(2,count)
    seed = 27+sign
    raw,mark = encode(n,linear_chart(n,F,seed),sign,seed,preserve=True)
    d,G,expand,_,free = acquire(raw)
    assert d==n and not free and len(G)==len(F)
    assert min(map(polar,G))>=8
    expected = words(n,G)
    assert len(expected)==cap
    S,_ = prepare(n,G)
    r = image_rank((1<<len(G))-1,S)
    assert r==2*count+2
    old = avoid(n,macaulay(n,saturated(n,G),2),50000)
    assert len(old)=={2:(111,148),3:(121,151)}[count][sign]
    assert len(raw)=={2:(5993,5741),3:(11480,13272)}[count][sign]
    accepted,log = read(raw,cap)
    assert accepted==[expand(x) for x in sorted(expected)]
    assert len(accepted)==cap
    print("clauses, names, row rank, old, actual, layers",
          len(raw),n,r,len(old),cap,log,flush=True)
    selected = accepted[0]
    assert selected[mark]==sign
    selector = Selector(selected,raw,sign)
    print("original Q",selector.Q,flush=True)
    probe(Field(selector.Q),selector)
    if count==3:
        short_print(tiny,sign,selected[mark])
        print("shortened physical weights",270336,306240+2*sign,flush=True)


if __name__=="__main__":
    tiny = packet()
    for sign in (0,1):
        for k in (2,3):
            case(k,sign,tiny)
