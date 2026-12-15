"""Check the rank objective and the real witness on different physical inputs."""
from hashlib import sha256
from itertools import product
from unittest.mock import patch

import compatible_selector_arms_on_hidden_cubic_maps as arms
from check_conflict_first_splits_with_one_hole_per_parity_component import (
    EIGHT, attempt, close, elim, first, gate_polys, hidden, masks, measured, raw,
    safe, valid,
)


def uncharged(t):
    # A pair of guarded monochromatic-edge tests, using two private copies.
    # The two possible guard signs must cover opposite copies.
    n = 3+2*t
    laws = set()
    for d in [0,1]:
        for sign in [0,1]:
            u,v = 1<<n, 2<<sign
            n += 1
            laws.add((1,1-d,u,v,0))
            for h in range(t):
                i = 1 << (3+d*t+h)
                laws.update([(i,1-sign,u,v,0),(u,1,1,i,d^sign),(v,1,1,i,d^sign)])
    F,H = measured(sorted(laws),7)
    assert n == 7+2*t and all(w for m,w in H)
    return n,F,H


def augmented(d):
    W = EIGHT+[(2,1,1,8,1),(1,0,32,64,0),(16,1,1,8,d)]
    return 8,*measured(W,7)


def optimum(n,H):
    """Erase actual measured rows, including every row on each omitted sign."""
    T = arms.Omission(n,H)
    def possible(D):
        rows = [raw.multiply(n,2*i+1-b,p)
                for i,z in T.system.items() for b,arm in enumerate(z) if D.get(i)!=b
                for p in arm]
        direct = len(raw.Span(rows).basis) == T.rank
        assert direct == T.independent(D.items())
        return direct
    full = 0
    cost = len(T.choices)
    for signs in product((0,1,2),repeat=len(T.choices)):
        D = {i:b for i,b in zip(T.choices,signs) if b < 2}
        if possible(D):
            k = len(signs)-len(D)
            cost = min(cost,k)
            full += int(k==0)
    D = T.best()
    assert possible(D) and len(T.choices)-len(D)==cost
    return cost,full


def receiver(source, seed, budget, charged, expected):
    n,F,H = source
    assert close(n,F)[0] == set(H)
    assert all((C&7).bit_count() <= 1 for C in raw.parts(raw.links(n,H)))
    assert optimum(n,H)==charged
    N,rows,names = hidden(n,masks(n,F),seed)
    h = sha256()
    for row in rows:
        h.update(row.to_bytes((N*N+N+8)//8,"little"))
    print("input",n,N,len(rows),seed,h.hexdigest(),flush=True)
    charts = []
    def remember(a,r):
        charts.append(raw.recover(a,r))
        return charts[-1]
    report = []
    with patch.object(arms,"recover",remember):
        answer,x = arms.received(N,rows,6,budget,report)
    print("measured",report)
    assert answer == expected
    if x is not None:
        assert not raw.values(rows,raw.point(N,x))
        old = raw.values(names[3:3+n],2*x+1)
        assert all(old & m != v for m,v in F)
        print("lift",old)
    compared = []
    for c in raw.presentations(charts[0]):
        G = raw.corner_list(c)
        S = raw.links(n,G)
        if S is None:
            continue
        assert not safe.unavoidable(n,S)
        assert optimum(n,G)==charged
        greedy = attempt(n,G,0)[0]
        if n==8:
            assert greedy=="OPEN"
            assert elim(n,gate_polys(n,G))[0]==first.decide(n,G,3)[0]==answer
        compared.append(greedy)
    assert len(compared)==2
    print("greedy",compared)


if __name__ == "__main__":
    for d in (1,0):
        source = augmented(d)
        n,F,H = source
        assert valid(n,H) == ([149,213] if d else [])
        assert len(F)==31 and len(H)==32
        task = arms.Omission(n,H)
        assert task.rank == 15 and not task.branch
        assert task.choices == {16:[(16,0)],4:[(4,1)],2:[(2,0)]}
        assert all(task.dual[task.groups[i,b][0]]==1 for i,b in [(16,0),(4,1),(2,0)])
        receiver(source,83147,2,(2,0),"YES" if d else "NO")
    for t in [1,2]:
        receiver(uncharged(t),83143,1,(int(t==1),2**(t+1)*(2**t-2)),"YES")
