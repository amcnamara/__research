"""Two masks sharing a payload, selected full tower masks and sparse failures."""
from itertools import combinations, product
from math import comb
from random import Random

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, Alphabet, parity
from reading_complete_parities_on_a_shared_public_source import (
    Weighted, cell_layout, pc, port_check, quotient_dim, rank, test_pair)
from testing_the_rank_profile_of_a_signed_power_mask import drop, monomials, top_table


def joint_quadratics():
    # The first 49 ports use only powers 1,3,5, all of degree at most two.
    masks = (368180482138849,255516395840648)
    row = 3280
    data = top_table(12,12,15,2)
    scored = total = 0
    profiles = set()
    for x in (0,1261):
        source = cell_layout(2,x)
        free = quotient_dim(pc(12,source).dims(),[1,2,2])
        body = HashBody(12,source)
        assert free == (1,12,65,186)
        for a,b,d in product(range(2),repeat=3):
            main = pc(13,source)
            U = row ^ a
            V,W = (s ^ sum(1 << main.location[m] for m,q in data.items()
                           if parity(h & q))
                   for h,s in zip(masks,(b,d),strict=True))
            R = 2 << 12
            for h,s in zip(masks,(b,d),strict=True):
                code = s ^ parity(h & body.field.tag(x,body.t))
                hist = body.history(1,4,[U]+[0]*(body.q-2),h,s)
                arms = public_rows(body,None,hist)
                for target in range(2):
                    word = body.complete(hist,target,[x])
                    accepted = verify(body,hist,target,arms[target],word)
                    scored += 1
                    assert accepted == (target==code and not parity(U & (1+2*x)))
            side = Weighted([1,2,2,1],3)
            total += port_check(main,side,[U,V,W,R],free)
            # Compare every pair of possible signs, even if neither is
            # jointly viable. The new letter R remains free in this part.
            for i,j in product(range(2),repeat=2):
                test = pc(13,source,[U,V^i,W^j])
                other = Weighted([1,2,2,1],3)
                for m,t in zip((1,2,4),(0,i,j),strict=True):
                    other.add((1 << other.location[m])^t)
                total += port_check(test,other,[U,V,W,R],free)
            # Couple the two terminal answers by a conditional equation.
            # R*(V+W) = U+1, then R+W=0, then V=1.
            condition = main.mul(V^W,12)^U^1
            def q(*masks):
                return sum(1 << side.location[m] for m in masks)
            for rule,t in ((condition,q(10,12,1,0)),(R^W,q(8,4)),(V^1,q(2,0))):
                main.add(rule)
                side.add(t)
                profiles.add(main.dims())
                total += port_check(main,side,[U,V,W,R],free)
    print("signed masks and side columns",body.n,len(body.base),scored,total,sorted(profiles))


def mult_rank(n, forms, i, s):
    at = {v:j for j,v in enumerate(monomials(n,i+s))}
    return rank(sum(1 << at[w|y] for w in f if not w&y)
                for f in forms for y in monomials(n,i))


def simultaneous():
    # No selection on individual low powers here.
    n,t,s = 16,24,5
    data = {m:z for m,z in top_table(n,n,t,s).items() if m.bit_count()==s}
    rng = Random(318742)
    forms = []
    for _ in range(4):
        h = rng.getrandbits(1+t*n)
        forms.append({m for m,z in data.items() if parity(z&h)})
    for lost in range(4):
        sizes = [mult_rank(n,forms,i,s) for i in range(3)]
        assert sizes==[4*comb(n,i) for i in range(3)]
        print("complete",lost,[len(f) for f in forms],sizes)
        repl = rng.getrandbits(n-1)
        forms = [drop(f,n,repl) for f in forms]
        n -= 1

    # Every nonzero binary combination individually passes through
    # degree one. The second form fails that test after the first.
    data = top_table(4,4,8,2)
    pair = [{m for m,z in data.items() if m.bit_count()==2 and parity(h&z)}
            for h in (4<<5,1<<5)]
    ranks = [mult_rank(4,[f],1,2) for f in pair+[pair[0]^pair[1]]]
    assert ranks==[4,4,4]
    assert mult_rank(4,pair,0,2)==2
    together = mult_rank(4,pair,1,2)
    assert together==4
    print("one by one",ranks,"together",together,"of",8)


def minors():
    # The contracted consecutive-run coefficient can be sampled directly
    # in the subfield. Test all rank requirements over that field.
    rng = Random(6185782)
    n = 64
    K = Alphabet(n)
    B = 4
    count = 0
    for _ in range(8):
        coeff = [rng.getrandbits(64) for _ in range(3)]
        table = []
        for j in range(B):
            table.append([K.power(c,1 << (j*8)) for c in coeff])
        for i in range(1,4):
            for cols in combinations(range(3),i):
                for rows in combinations(range(B),i):
                    A = [[table[r][c] for c in cols] for r in rows]
                    v = [rng.getrandbits(64) for _ in cols]
                    assert K.solve(A,v,unique=True) is not None
                    count += 1
    # The spaced samples deliberately use the first half of the cycle.
    print("subfield minors",count)


if __name__=="__main__":
    test_pair()
    joint_quadratics()
    simultaneous()
    minors()
