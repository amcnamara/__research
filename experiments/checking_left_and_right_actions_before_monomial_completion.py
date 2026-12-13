"""Control with no visible truth, a strict left-right distinction and PC checks."""

from random import Random

from affine_switches_in_a_public_monomial_order import degree_two_closure
from closed_public_products_below_the_last_degree import (
    apply,evaluate,invariant,isolation,operators,search,spectrum)
from surviving_public_selector_monomials import product_term


def right(W,actions):
    transposed = [[sum((c>>i&1)<<j for j,c in enumerate(m))
                   for i in range(len(W))] for m in actions]
    return spectrum(len(W),transposed)[0]


def wedge():
    # Coordinates numbered from 0. Neither of the two forms is a coordinate.
    p,q = {1,8},{4,16}
    for bit in (1,2,4,8,16):
        yield product_term(p,bit)^(p if bit==1 else q if bit==2 else set())
        yield product_term(q,bit)^(q if bit in (2,4) else set())


def first():
    for n in range(3,9):
        assert search(n,2,[])[1]["closed"]==[]
        for d in range(2,min(n,5)):
            chosen,st = search(n,d,isolation(n,5))
            assert chosen==[5] and len(st["closed"])==1
            if n==8:
                print("n,d,t,prior,total",n,d,chosen,st["prior"],st["basis"])
    eqs = list(wedge())
    closed = list(degree_two_closure(5,eqs).values())
    truth = [z for z in range(32) if all(not evaluate(f,z) for f in eqs)]
    assert len(closed)==7 and len(truth)==9
    for d,rows in [(2,eqs),(2,closed),(3,eqs)]:
        basis,b,A = operators(5,d,rows)
        W,M = invariant(basis,b,A)
        candidates = right(W,M)
        answers,report = search(5,d,rows)
        assert answers==[1] and 1 in truth
        if d==2:
            assert candidates==[6] and 6 not in truth
            assert M==[[1,0],[2,2],[0,2],[0,0],[0,0]]
        else:
            assert candidates==[1] and len(W)==1
        print("d, eqs, right, left, basis",d,len(rows),candidates,answers,report["closed"])


def audit():
    rng = Random(231)
    count = visible = hidden = false = 0
    for n in range(3,8):
        for _ in range(128):
            d = rng.randint(2,min(4,n))
            eqs = [{sum(1<<i for i in rng.sample(range(n),rng.randrange(d+1)))
                    for _ in range(rng.randint(1,6))} for _ in range(rng.randint(0,2*n))]
            basis,b,A = operators(n,d,eqs)
            W,M = invariant(basis,b,A)
            answers,r = search(n,d,eqs)
            truth = {z for z in range(1<<n) if all(not evaluate(f,z) for f in eqs)}
            live = {z for z in truth if any(evaluate(f,z) for f in r["closed"])}
            assert live<=set(answers)<=truth
            count += 1
            visible += len(live)
            hidden += len(truth-live)
            false += len(set(r["leaves"])-truth)
            # Direct maximality test by iterated deletion when small enough.
            if b<=10:
                sub = set(range(1<<b))
                while True:
                    new = {v for v in sub if all(apply(c,v) in sub for c in A)}
                    if new==sub:
                        break
                    sub = new
                assert sub=={apply(W,w) for w in range(1<<len(W))}
    print("systems, live points, other points, false leaves",count,visible,hidden,false)


if __name__=="__main__":
    first()
    audit()
