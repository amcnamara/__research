"""One altered implication changes the public diagonal list."""
from fractions import Fraction as Q
from random import Random
from itertools import combinations

from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from forced_public_choices_in_two_activation_halves import ternary
from one_corrected_parity_on_all_active_dummy_pairs import (
    Alphabet, Protected, Schedule, data_for_forms, dim, pair_count,
    satisfied, source,
)
from removing_hidden_products_and_periods_of_the_public_diagonal import (
    make, packed, read, weighted, expansion, periods, generic_periods, _evaluate,
)
from testing_unequal_private_dimensions_on_two_signed_words import B,group


def product_bits(z):
    v = z>>2
    return (v if z&1 else 0) + (v<<2 if z&2 else 0)


def fixture(broken=False,seed=3635):
    target = 13
    rng = Random(seed)
    d = 4
    n = 64
    H = source(target)
    g = 9
    H.extend(group(g))
    for i in range(g+B,n+1):
        H.extend(ternary((-i,),n))
    for i in range(2):
        for j in range(2):
            x,y,p = 1+i,3+j,5+2*i+j
            H.append((-x,-y,p))
            H.extend(ternary((-p,y),n))
            if p==8 and broken:
                H.extend(ternary((p,g),n))
            else:
                H.extend(ternary((-p,x),n))
    real = target | (product_bits(target)<<4)
    if broken:
        real |= 128
    assert [x for x in range(256) if satisfied(H,x,x)]==[real]
    R = [rng.getrandbits(n+1) for _ in range(16)]
    for i in range(4):
        z=1<<(5+i)
        for j in range(4):
            z ^= R[i*4+j]
        R[i*4] ^= z
    # Latent initial bits use the first and third address bits, and
    # positions one and two are pinned high. Both outputs stay legal
    # at the true address, including after the edit.
    coeff = [(1,0),(1,0),(0,1),(0,4)] + [(0,0)]*(1+2*pair_count(d))
    for s in range(4):
        u = d+1+pair_count(d)*(s//2)+(s%2)*(2*(dim(d)+1)+1)
        coeff[u] = (0,1<<s)
    A = Alphabet(d)
    F = Protected(n,H,d,R,data_for_forms(A,coeff),A,Schedule(A.q,[A.q]))
    return F,real


def exact(loops,terms,real):
    d = len(loops)
    m = (terms[0]-1).bit_length()+d
    wins = 0
    for j in range(1<<(m+d)):
        stream = iter((j>>d,j%(1<<d)))
        def random(k):
            v = next(stream)
            assert v < 1<<k
            return v
        c = make(max(loops),loops,terms,random)
        wins += c(real[0])^c(real[1])
    v = packed(real[0]^real[1],loops)
    assert terms.get(v,0) == (1-2*Q(wins,1<<(m+d)))*(1<<(m-d))
    return Q(wins,1<<(m+d))


def run(broken,seed=300):
    F,real = fixture(broken)
    n,H = F.full()
    p,C = rename(n,H,Random(seed))
    true = tuple(relabel(t,p) for t in F.pair(real))
    assert true[0]!=true[1] and satisfied(C,*true)
    affine = read(n,C,False)
    result = read(n,C,True)
    print('received',n,len(C),broken,flush=True)
    print(affine,result,flush=True)
    raw = set()
    original = set()
    for a in range(16):
        rep = F.pair(13|(a<<4))
        v = packed(relabel(rep[0],p)^relabel(rep[1],p),result.loops)
        raw.add(v)
        if a in {product_bits(z) for z in range(16)}:
            original.add(v)
    assert raw == affine.all_changes
    assert packed(true[0]^true[1],result.loops) in result.all_changes
    if not broken:
        assert result.all_changes == original
    live = exact(result.loops,result.terms,true)
    stale = exact(result.loops,weighted(original-{0}),true)
    rawscore = exact(affine.loops,affine.terms,true)
    assert live > Q(1,2) and (stale<Q(1,2))==broken
    assert (result.gates,result.r,result.b,live,stale) == (
        (3,5,5,Q(37,64),Q(3,8)) if broken else (4,4,3,Q(3,4),Q(3,4)))
    print('real',live,'old rule',stale,'discard gates',rawscore,flush=True)


def screens(seed=305):
    rng = Random(seed)
    # Compare the sparse and dense comparison rules. Quotient
    # complements can depend on the order of rows visited.
    for r in range(1,7):
        for _ in range(8):
            poly = {rng.randrange(1<<r): rng.randrange(1,8) for _ in range(4)}
            A = periods(r,poly)
            B = generic_periods(r,poly)
            truth = [_evaluate(poly,t) for t in range(1<<r)]
            n = sum(all(v==truth[u^i] for u,v in enumerate(truth)) for i in range(1<<r))
            assert n*(1<<len(A))==n*(1<<len(B))==1<<r
            for cols in (A,B):
                assert set(truth)=={truth[t] for t in range(1<<r)
                                   if all((not t>>j&1) or j in cols for j in range(r))}
    # All subsets of the seven nonzero masks on three positions.
    for s in range(1,8):
        for Z in combinations(range(1,8),s):
            W = weighted(Z)
            assert all(W[z]<0 for z in Z)
            for i in range(8):
                assert sum((-1)**((j&i).bit_count()%2)*c for j,c in W.items())>=0
    print('periods 48, spectra 127',flush=True)


def larger(seed=2262):
    # The index map of a k=4 example alone, before adding the shared
    # evaluation gates. No claim of enumerating its printed ternaries.
    rng = Random(seed)
    rows = [rng.getrandbits(32) for _ in range(9)]
    def at(a):
        x = rows[0]
        for i in range(8):
            if a>>i&1:
                x ^= rows[i+1]
        z = 0
        for i in range(8):
            z ^= 1<<((x>>(4*i))&15)
        return z
    def lifted(z):
        return at(sum(((z>>i)&1)*((z>>4)&3)<<(2*i) for i in range(4)))
    plain = expansion(16,4,at)
    gate = expansion(14,8,lifted)
    u = periods(16,plain)
    v = periods(14,gate)
    assert len(u)==8 and len(v)==6
    assert all(_evaluate(plain,x)==at(x) for x in range(1<<16))
    assert all(_evaluate(gate,x)==lifted(x) for x in range(1<<14))
    p = {at(z) for z in range(1<<8)}
    q = {lifted(z) for z in range(1<<6)}
    assert q<=p
    print('structured k=4',len(plain),len(gate),len(u),len(v),len(p),len(q),flush=True)


if __name__=='__main__':
    screens()
    larger()
    run(False)
    run(True)
