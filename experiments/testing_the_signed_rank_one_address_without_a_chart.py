"""Compare identical visible source dimensions after changing one gate."""
from testing_unequal_private_dimensions_on_two_signed_words import B,group
from random import Random
from fractions import Fraction as Q
from a_changed_product_in_a_public_diagonal_address import (
    Protected, Alphabet, ternary, data_for_forms, Schedule, satisfied,
    pair_count, dim, rename, relabel, exact,
)
from obtaining_a_cut_by_prolonging_the_completed_address_constraints import (
    read, packed, weighted, chooser, perfect,
)
from removing_hidden_products_and_periods_of_the_public_diagonal import read as old
from prolonging_quadratic_tests_on_the_public_address import matrix


def build(target,mixing,indices,coefficient,gate=True,seed=773):
    rng = Random(seed)
    d = 4
    n = 64
    H = list(group(7))
    for i in range(4):
        H.extend(ternary((7,(i+1)*(1 if target>>i&1 else -1)),n))
    for x,y,z in ((1,4,5),(2,3,6)):
        H.append((-x,-y,z))
        H.extend(ternary((-z,x),n))
        H.extend(ternary((-z,y),n))
    if gate:
        H.extend(ternary((-5,6),n))
        H.extend(ternary((5,-6),n))
    for i in range(7+B,n+1):
        H.extend(ternary((-i,),n))
    pos = lambda u: u | (((u&1)&(u>>3))<<4) | (((u>>1)&(u>>2)&1)<<5)
    real = pos(target)
    assert [v for v in range(64) if satisfied(H,v,v)]==[real]
    R = [rng.getrandbits(n+1) for _ in range(16)]
    for i,key in enumerate(mixing):
        z=key<<1
        for j in range(4):
            z ^= R[i*4+j]
        R[i*4] ^= z
    forms = [(1,0),(1,0),(0,1),(0,4)] + [(0,0)]*(1+2*pair_count(d))
    for s,u in enumerate(indices):
        j = d+1+pair_count(d)*(s//2)+(s%2)*(2*(dim(d)+1)+1)
        forms[j] = (int(s==1),u)
    A = Alphabet(d)
    polys = data_for_forms(A,forms)
    polys[2].append(coefficient)
    F = Protected(n,H,d,R,polys,A,Schedule(A.q,[A.q]))
    return F,real


def pilot(gate=True,target=3,seed=6975):
    F,t = build(target,(3,5,9,7),(1,6,10,14),7,gate=gate)
    n,H = F.full()
    p,C = rename(n,H,Random(seed))
    oldlist = old(n,C)
    P = read(n,C)
    cut = chooser(n,C,Random(44).getrandbits)
    assert cut.nonlinear==()
    pair = [relabel(v,p) for v in F.pair(t)]
    assert satisfied(C,*pair) and pair[0]!=pair[1]
    assert P.loops==oldlist.loops
    assert oldlist.gates==0 and oldlist.r==oldlist.b==4
    assert len(oldlist.all_changes)==7
    assert perfect(P.loops,oldlist.all_changes) is None
    assert P.unresolved==0
    assert P.trace==([1,5,10,10] if gate else [1,5,11,15,16,16])
    assert len(P.changes)==(4 if gate else 7)
    assert read(n,C,9).words is None
    def view(v):
        return [relabel(w,p) for w in F.pair(v)]
    actual = packed(pair[0]^pair[1],P.loops)
    candidates = {matrix(2,i,j) for i in range(4) for j in range(4)}
    if not gate:
        candidates = set(range(16))
    assert {packed(view(v)[0],P.active) for v in candidates}==set(P.words)
    assert actual in P.changes
    assert {packed(a^b,P.loops) for a,b in map(view,candidates)}==P.changes
    prior = exact(P.loops,oldlist.terms,pair)
    assert prior==Q(37,64)
    if gate:
        assert all(cut(x)^cut(y) for x,y in map(view,candidates) if x!=y)
        live = Q(1)
    else:
        live = exact(P.loops,weighted(P.changes-{0}),pair)
        assert live==prior
    print('input',n,len(C),gate,target,'sizes',P.trace,'directions',sorted(P.changes),
           'hit',actual,'scores',prior,live,flush=True)
    return cut,pair


if __name__=='__main__':
    good,_ = pilot()
    pilot(False)
    _,bad = pilot(False,6)
    print("stale",good(bad[0])^good(bad[1]),flush=True)
    assert not (good(bad[0])^good(bad[1]))
    pilot(seed=7221)
