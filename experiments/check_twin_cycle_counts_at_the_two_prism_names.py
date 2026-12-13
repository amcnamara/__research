"""Independent local enumerations, exact clean ranks and both signed raw counts."""
from collections import Counter
from itertools import product

from a_single_prism_cycle_in_each_of_two_orders import (
    TwoCycles, PathFormula, compiled, orbit, path, toy, unrank, weights)
from check_boundary_weights_in_one_cycle_of_paired_prism_contacts import checksmall, raw


def legal_masks(n):
    if n<=0:
        yield 0
    else:
        for s in legal_masks(n-1):
            yield 2*s
        for s in legal_masks(n-2):
            yield 4*s+1


def old_splice():
    """Two identical forward blocks. For mirror placement follow the targets as given."""
    table = {}
    for i,j in product(range(4),range(4,8)):
        a = [3,0,1,2,7,4,5,6]
        a[i],a[j] = a[j],a[i]
        assert orbit(a)
        at = 7
        seen = set()
        while at>=0:
            assert at not in seen
            seen.add(at)
            at = a[at]-1
        assert len(seen)<8
        ctr = Counter()
        for s in legal_masks(9):
            if all(not (s>>(k+1)&1) or (s>>u&3) for k,u in enumerate(a)):
                ctr[s&1,s>>8] += 1
        table[i,j] = tuple(ctr[k] for k in product(range(2),repeat=2))
    print("mirrored cycles joined, all forward paths short",table)
    assert table[0,5]==(4,0,6,1) and table[1,5]==(7,1,6,2)
    # For any fixed directed path, intersect the mask sets of all its legal arcs.
    total = 0
    for n in range(3,12):
        legal = [s for s in legal_masks(n) if s>>(n-1)]
        test = {(i,j):sum(1<<k for k,s in enumerate(legal)
                          if not (s>>i&1) or (s<<(j==-1))>>max(0,j)&3)
                for i in range(n) for j in range(-1,n)}
        # j=-1 names the preceding external zero and position zero.
        def walk(x,unseen,allowed):
            if not unseen:
                if x==0:
                    return 0
                assert allowed & test[x,-1]
                return 1
            return sum(walk(j,unseen-{j},allowed & test[x,j])
                       for j in unseen if j!=x-1)
        count = walk(n-1,set(range(n-1)),(1<<len(legal))-1)
        print("open path, positive terminal possible",n,count)
        total += count
    assert total==1350069


def price_table():
    for t in range(1,4):
        p = path(t)
        assert set(p)==set(range(8*t+1))
        assert all(i not in (j,j+1) for i,j in zip(p,p[1:]))
        counter = Counter()
        for s in legal_masks(len(p)):
            if all(not (s>>i&1) or (s>>j&3) for i,j in zip(p,p[1:])):
                for e in range(s>>p[-1]&1,2):
                    counter[e,s&1,s>>(8*t)] += 1
        w = weights(t)
        assert all(counter[e,a,b]==w[e][a][b] for e,a,b in product(range(2),repeat=3))
        print("direct table",t,w)
    for t in range(1,7):
        p = path(t)
        for e,a,b in product(range(2),repeat=3):
            count = weights(t)[e][a][b]
            ways = {frozenset(unrank(t,e,a,b,i)) for i in range(count)}
            assert len(ways)==count
            assert all((0 in s)==a and (8*t in s)==b and
                       all(i+1 not in s for i in s) and (e or p[-1] not in s) and
                       all(i not in s or j in s or j+1 in s for i,j in zip(p,p[1:]))
                       for s in ways)
    for t in range(1,513):
        p = path(t)
        q = 1<<t
        w = weights(t)
        assert w[1][0][0]>=2*w[0][0][0]
        if t>=4:
            assert w[0][0][0]>=q*q and w[1][0][0]<=16*q*q
        assert max(w[e][a][b] for e,a,b in product(range(2),repeat=3) if a+b)<=3*q
    print("all eight prices, all ranks through t=6, inequalities through t=512")


def short():
    for block in (False,True):
        z = toy(1,blocked=block)
        h = z.contacts
        direct = [(116,80),(79,117)] if not block else [(115,32),(79,68)]
        labelled = checksmall(h,direct,"blocked" if block else "open")
        legal = raw(h)
        valid = [set()] if block else [set(),{0,1},{0,2}]
        assert orbit(z.perm) and orbit(h.sigma)
        clean = {frozenset(x) for x in legal if x.isdisjoint(z.tips)}
        expected = {frozenset(z.clean_flags(s,j)) for s in valid
                    for j in range(24 if s else 9)}
        assert expected==clean
        print("short",block,len(clean),"of",len(labelled))


def formulas():
    for n,clauses in ((1,()),(1,((1,1,1),)),(1,((1,1,1),(-1,-1,-1))),
                      (3,((1,2,3),)),(2,((1,1,-2),(-1,-1,2)))):
        p = PathFormula(n,clauses)
        for t in (1,4):
            z = TwoCycles(p.route,t)
            count = 0
            for x in range(1<<n):
                if not all(any(bool(x>>(abs(v)-1)&1)==(v>0) for v in c) for c in clauses):
                    continue
                s = p.active(x)
                real = {z.real[i] for i in s}
                power = sum(j in real or (j+1)%z.n in real for j in z.exits.values())
                assert power==p.power
                top = z.clean_base*z.factor**p.power
                for r in (0,int(top)//2,int(top)-1):
                    a = z.clean_flags(s,r)
                    assert a&set(z.real.values())==real
                    assert all((i+1)%z.n not in a and
                               (z.perm[i] in a or (z.perm[i]+1)%z.n in a) for i in a)
                count += 1
            print("words",n,clauses,t,z.n,count,p.power)
    p,z = compiled(1,[(1,1,1)])
    assert z.n==66610 and z.t==252 and z.bound()*32==1
    h = z.contacts
    assert orbit(z.perm) and not orbit(h.sigma)
    for chosen,power in ((set(),0),(p.active(1),p.power)):
        top = int(z.clean_base*z.factor**power)
        for j in (0,top-1):
            labels = h.selection(z.clean_flags(chosen,j))
            assert (9*z.n+2 in labels)==bool(chosen)
            assert (9*z.n in labels)!=bool(chosen)
        print("compiled",z.n,"flags",len(h.triples),"triples",power,top.bit_length())


if __name__=="__main__":
    old_splice()
    price_table()
    short()
    formulas()
