"""A control on the reduced eight-point print, deliberately outside
the asymptotic upper-bound regime. Compare the diagonal-only game with
one two-position correction and with parity over all array cells.
"""
from random import Random
from collections import Counter
from itertools import combinations, product

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    circuit, X, rename, relabel, parity, insert, perfect, packed,
)
from using_one_visible_change_to_correct_the_diagonal import (
    guards, addresses,
)
from choosing_after_projection_on_the_legal_public_fibres import read


def small_game(n,C):
    P = read(n,C,power=4)
    loops = P.loops
    V = sorted(P.images)
    assert P.calls==32 and len(V)==8
    # Column patterns of every linear diagonal mask, including duplicates.
    patterns = {}
    for a in range(256):
        t = sum(parity(a&v)<<i for i,v in enumerate(V))
        patterns.setdefault(t,a)
    relations = [h for h in range(1,256) if all(not parity(t&h) for t in patterns)]
    assert len(patterns)==128 and relations==[55]
    missing = [i for i in range(8) if 55>>i&1]
    assert all((255^(1<<i)) in patterns for i in missing)
    assert max((55&t).bit_count() for t in patterns)==len(missing)-1
    print("diagonal",V,missing,[patterns[255^(1<<i)] for i in missing],flush=True)
    control = guards(loops,C)
    for i,j in combinations(range(8),2):
        delta = sum((v>>i&v>>j&1)<<s for s,v in enumerate(V))
        b = patterns.get(255^delta)
        if b is not None and not (b>>i&1 or b>>j&1):
            A = [h for h in range(8) if b>>h&1]
            cut = addresses(loops,control,A,[i],[j])
            print("correct",i,j,b,cut.nonlinear,cut.table,flush=True)
            return cut,loops,control,V
    raise AssertionError


def check():
    F,true = circuit(400)
    n,C = F.full()
    perm,Q = rename(n,C,Random(847))
    assert n==1110940 and len(Q)==4614867
    cut,loops,control,V = small_game(n,Q)
    assert list(loops)==sorted(abs(perm[F.tags[i,i]]) for i in range(8))
    u,v = (relabel(a,perm) for a in F.pair(true))
    assert cut(u)!=cut(v)
    visible = [abs(perm[w]) for w in F.tags.values()]
    assert set(loops)<=set(visible)
    # The table is evaluated on its actual signed readings. Within the
    # formal family only the changed sites and loop readings are needed.
    # No assertion that the private clauses pass on those readings.
    basis = {}
    changes = set()
    readings = Counter()
    for x,y in product(X,range(4)):
        left,right,r = F.direct(F.raw(x|(y<<6)))
        a,b = [sum(((word[i]&word[j])^(perm[w]<0))<<(abs(perm[w])-1)
                   for (i,j),w in F.tags.items()) for word in [left,right]]
        row = packed(a^b,loops)
        readings[row] += 1
        common = sum(((row>>i&1)^(t<0))<<(abs(t)-1) for i,t in enumerate(control))
        assert cut(a|common)!=cut(b|common)
        flip = packed(a^b,visible)
        insert(basis,flip)
        changes.add(flip)
        if x|(y<<6)==true&255:
            assert flip==packed(u^v,visible) and row==packed(u^v,loops)
            assert all((u>>(abs(t)-1)&1)==(v>>(abs(t)-1)&1)==
                       (common>>(abs(t)-1)&1) for t in control)
    assert readings=={z:4 for z in V}
    assert cut.nonlinear==(279791,347639) and cut.table==8
    whole = perfect(visible,changes)
    print("array",len(visible),len(changes),len(basis),whole is not None)
    assert whole and len(changes)==32 and len(basis)==21
    mask = packed(whole.linear,visible)
    assert all(parity(v&mask) for v in changes)
    assert whole(u)!=whole(v)


if __name__=='__main__':
    check()
