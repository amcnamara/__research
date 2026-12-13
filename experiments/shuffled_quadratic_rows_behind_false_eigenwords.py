"""Affine obfuscation, proper signed rows and the rank after invisible equations."""

from affine_products_on_an_invisible_public_space import times
from closed_public_products_below_the_last_degree import bits, search
from counting_after_an_invisible_public_space import fiber, recover, valid
from near_uniform_protected_syndromes_by_affine_sampling import Field
from reading_switch_witnesses_at_the_actual_public_address_rows import (
    Field as AddressField, Selector, probe)
from semilinear_shift_grouping import inverse
from testing_public_signed_triples_without_a_complete_border import acquire, encode, polar, solve


def mixed(k,m):
    if k<4 or k&(k-1):
        raise ValueError("power of two at least four required")
    h = sum(1<<i for i in range(0,k,2))
    public = [(1<<(k+j)) ^ h for j in range(m)]
    for i in range(k):
        shift = sum(1<<((i+j)%k) for j in range(k//2-1))
        public.append(shift^public[0])
    return inverse(public)


def family(k,r,s,yes):
    f = Field(1<<r)
    cube = lambda a:f.mul(f.mul(a,a),a)
    values = {cube(a) for a in range(f.q)}
    target = 1 if yes else min(set(range(f.q))-values)
    n = k+r+2*s
    chart = mixed(k,n-k)
    system = [times(set(bits(chart[i])),chart[j])
              for i in range(k) for j in range(i+1,n)]
    group = [{0} if target>>i&1 else set() for i in range(r)]
    args = chart[k:k+r]
    for i,a in enumerate(args):
        for j,b in enumerate(args):
            value = f.mul(f.mul(1<<i,1<<i),1<<j)
            monomial = times(set(bits(a)),b)
            for h in bits(value):
                group[h.bit_length()-1] ^= monomial
    extra = {0}
    pairs = chart[k+r:]
    for a,b in zip(pairs[::2],pairs[1::2],strict=True):
        extra ^= times(set(bits(a)),b)
    return n,system+group+[extra]


def pin(eqs,i,value):
    lower = (1<<i)-1
    out = []
    for f in eqs:
        y = set()
        for v in f:
            if value or not v>>i&1:
                y ^= {(v&lower) | ((v>>(i+1))<<i)}
        out.append(y)
    return out


def check(k,r,s,yes,seed,sign,do_pins):
    n,system = family(k,r,s,yes)
    rows,_ = encode(n,system,sign,seed)
    old,info = solve(rows)
    assert not old and len(info["closed"])==len(info["leaves"])==k
    primary,eqs,expand,_,free = acquire(rows)
    assert n==primary and not free and min(map(polar,eqs))>=4
    assert all(not valid(rows,expand(z)) for z in info["leaves"])
    pinned,ranks = [],[]
    if do_pins:
        for j in range(n):
            for b in range(2):
                reduced = pin(eqs,j,b)
                trial,report = search(n-1,2,reduced)
                size = len(report["closed"])
                assert not trial and len(report["leaves"])==size
                assert k//2-1 <= size <= k//2+1
                rank = fiber(n-1,reduced).rank
                assert rank==size*(n-k-1)+size*(size-1)//2+r+1
                assert rank>len(rows).bit_length()
                ranks.append(rank)
                pinned.append(size)
        print("raw primary pins",len(pinned),min(pinned),max(pinned),min(ranks),max(ranks))
    result,word,notes = recover(rows, strengthen=True)
    print("yes, rows, result, data",yes,len(rows),result,notes,flush=True)
    assert notes["rank"]==len(system)==k*(n-k)+k*(k-1)//2+r+1
    assert notes["reduced"]==r+1 and notes["width"]==k
    assert notes["count"]==(3*(4**s-2**s)//2 if yes else 0)
    assert result==("verified" if yes else "impossible")
    if yes:
        assert valid(rows,word)
    return rows,word


if __name__=="__main__":
    field = AddressField(1<<38)
    for k,seed,sign in ((4,112,1),(8,119,0)):
        for yes in (False,True):
            rows,word = check(k,8,3,yes,seed,sign,True)
            if yes:
                probe(field,Selector(word,rows,sign))
