"""Exact evaluation ranks, a sharp additive shift and the coverage boundary."""

from random import Random

from extending_the_low_evaluations_of_a_mixed_public_filter import (
    acquire, evaluate, insert, read, saturated, solve, terms, units)
from one_hidden_word_without_visible_binary_equations import (
    change, encode, initial)
from splitting_several_mixed_quadratics_before_public_filtering import (
    printed, scrambled)
from surviving_public_selector_monomials import macaulay
from testing_affine_identities_when_the_mixed_polar_has_rank_two import linear_chart


def truth(n,F):
    return [z for z in range(1<<n) if all(not evaluate(f,z) for f in F)]


def audit(n,F,allowance):
    X = truth(n,F)
    words,log = solve(n,F,max(1,len(X)),allowance)
    assert words==X
    # Direct evaluations at all actual zeros. No assumed primary chart.
    pivots = {}
    for d,r,_ in log:
        for u in terms(n,d):
            if d>1 and u.bit_count()<d:
                continue
            insert(pivots,sum(1<<i for i,x in enumerate(X) if x&u==u))
        assert r==len(pivots)
    return log


def small():
    rng = Random(1365)
    counts = [0,0]
    for seed in range(120):
        n = 3+seed%4
        base = []
        for _ in range(seed%10):
            x,y = rng.sample(units(n),2)
            g = {x|y}
            if rng.randrange(2):
                g ^= {x}
            if rng.randrange(2):
                g ^= {y}
            if x in g and y in g:
                g ^= {0}
            base.append(g)
        c = 1+seed%2
        base += [{u for u in terms(n,2) if rng.randrange(2)} for _ in range(c)]
        rows = linear_chart(n,base,seed)
        for _ in range(12):
            if len(rows)>1:
                i,j = rng.sample(range(len(rows)),2)
                rows[i] ^= rows[j]
        log = audit(n,rows,2*c)
        counts[bool(log[-1][1])] += 1
    print("full-rank comparisons on NO and YES",counts)


def sharp():
    for s in range(2,6):
        n = 2*s
        q = {0}|{3<<(2*i) for i in range(s)}
        F = [q]
        assert saturated(n,F)==F
        log = audit(n,F,2)
        leading = sum(1<<(2*i) for i in range(s))
        # The indicator with all those bits zero is absent from these rows.
        assert all(leading not in f for f in macaulay(n,F,s+1).values())
        misses = solve(n,F,len(truth(n,F)),1)
        print("pairs, exact ranks, one degree less",s,
              [r for _,r,_ in log],[r for _,r,_ in misses[1]])
        if s==2:
            assert misses[0] is None and misses[1][-1][1]==10 and log[-1][1]==6


def printed_pair():
    for yes in (False,True):
        rows = printed(8,scrambled(37,yes),0)
        n,F,expand,_,_ = acquire(rows)
        log = audit(n,F,4)
        result,trace = read(rows,6,4)
        assert len(rows)==1271 and len(result)==6*int(yes) and log==trace
        assert result==list(map(expand,truth(n,F)))
        print("two filters",len(rows),len(result),log)


def outside():
    F = change(12,initial())
    for sign in (0,1):
        # Reuse this list as the earlier generator did. The printer can mix it.
        rows,_ = encode(12,F,sign,315+sign)
        n,G,_,_,_ = acquire(rows)
        assert len(truth(n,G))==1
        words,log = read(rows,1)
        assert words is None and log==[(1,13,299)]
        print("unique without coverage",len(rows),log)


if __name__=="__main__":
    small()
    sharp()
    printed_pair()
    outside()
