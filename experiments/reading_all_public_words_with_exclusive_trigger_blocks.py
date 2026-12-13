"""The filter has high affine identity rank. Enumerate all its accepted words."""

from check_both_verified_words_at_one_more_wrong_prism_chain import (
    checked_pair, dense_word, half, image)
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


def wrong_source_mark(tiny,sign,bit):
    """Check the shortcut that substitutes an arbitrary source bit for y."""
    assert bit!=sign
    a,f,m,rows = tiny
    key = (3,3) if sign else (0,2)
    shift = image(rows,dense_word(m,a.encode(a.outer.words[key])))
    u = bit+2
    raw = a.encode(a.outer.words[u if u&1 else 0,u])
    s = image(rows,half(m,{i for i,b in enumerate(raw) if b}))
    ok,left,right,costs = checked_pair(m,f,rows,shift,s)
    assert not ok and left==(0,"verified",1) and right==(0,"decline",3)
    assert costs==[270336]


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
    # The signed generator changes the polarity of an existing primary.
    # The public pair construction separately appends a forced input y.
    agree = sum(w[mark]==sign for w in accepted)
    assert agree=={2:(32,32),3:(33,38)}[count][sign]
    other = next(w for w in accepted if w[mark]!=sign)
    for assignment in (selected,other):
        selector = Selector(assignment,raw,sign)
        offset = 2*len(assignment)
        assert selector.variables[offset:offset+2]==bytes((1-sign,sign))
        print("original Q, source agreements, mark, y",
              selector.Q,agree,assignment[mark],sign,flush=True)
        probe(Field(selector.Q),selector)
    if count==3:
        short_print(tiny,sign,selected[mark])
        print("shortened physical weights",270336,306240+2*sign,flush=True)
        wrong_source_mark(tiny,sign,other[mark])


if __name__=="__main__":
    tiny = packet()
    for sign in (0,1):
        for k in (2,3):
            case(k,sign,tiny)
