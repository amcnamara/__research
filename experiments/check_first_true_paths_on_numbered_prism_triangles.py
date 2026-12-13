"""Compare first-true paths with a census that receives only shuffled labelled triples."""
from itertools import product
from random import Random

from check_all_three_addresses_on_the_fixed_pair_prism_guard import solve
from permuted_singletons_on_cycles_of_paired_prism_contacts import bitset,compact
from reading_triangle_choices_at_a_numbered_prism_marker import ChoiceCensus
from satisfying_paths_in_triangles_of_paired_prism_contacts import (
    PathFormula,Route,TrianglePlacement)


def toys():
    q = Route()
    for i in range(3):
        q.flag()
    for i in range(3):
        q.step(i,(i+1)%3)
    obj = TrianglePlacement(q)
    price = {}
    for x in product(range(2),repeat=3):
        s = {i for i,b in enumerate(x) if b}
        if q.accepts(s):
            price[x] = 1<<len(obj.available(s)[1])
    assert price=={(0,0,0):1,(1,1,1):8}
    assert ChoiceCensus(obj.contacts.triples,1).counts==(1,8)
    print("three implications",price)
    q = Route()
    end = q.choose(q.flag(),[[],[]])
    q.step(end,0)
    for want in (16,48):
        g = TrianglePlacement(q)
        contacts = g.contacts
        counts = ChoiceCensus(contacts.triples,1)
        assert counts.counts==(1,want)
        print("fork",counts.counts,"triangles",contacts.n//3)
        if want==16:
            q.paired.difference_update(q.conflicts.pop())
    # Identifying the return with the entrance removes one optional predecessor.
    q = Route()
    q.flag()
    first = q.exclude(q.flag(),q.flag())
    last = q.exclude(q.flag(),q.flag())
    q.step(0,*first)
    for a,b in zip(first,last):
        q.step(a,b)
        q.step(b,0)
    g = TrianglePlacement(q)
    assert ChoiceCensus(g.contacts.triples,1).counts==(1,8)
    for enabled in (True,False):
        t = compact(enabled)
        all_choices = [t.selection(a) for a in t.direct()]
        for marker in (0,1,2,9*t.n,9*t.n+1,9*t.n+2):
            answer = ChoiceCensus(t.triples,marker)
            n = sum(marker in choice for choice in all_choices)
            assert answer.counts==(len(all_choices)-n,n)
            for b,total in enumerate(answer.counts):
                assert all(set(answer.selection(b,j)) in all_choices for j in range(total))


def assignments(p):
    return {w for w in range(1<<p.n) if all(any(
        bool(w>>(abs(l)-1)&1)==(l>0) for l in clause) for clause in p.clauses)}


def check(p,seed,full_split=False):
    truth = assignments(p)
    want = 1,len(truth)<<p.power
    rng = Random(seed)
    g = p.contacts
    order = list(range(len(g.triples)))
    rng.shuffle(order)
    t = [tuple((k,x*27+19) for k,x in enumerate(g.triples[i])) for i in order]
    calls = []
    for reverse in (False,True):
        marker = order.index(1-int(reverse))
        table = ChoiceCensus(t,marker)
        calls.append(table.calls)
        assert table.counts==(want[::-1] if reverse else want)
        assert len(table.dead)==2*len(p.placement.optional)
        for bit,total in enumerate(table.counts):
            if not total:
                continue
            for labels in [table.selection(bit,0),table.selection(bit,total-1),
                           table.draw(rng,bit=bit)]:
                assert all(len({t[e][j] for e in labels})==len(labels) for j in range(3))
                actual = {order[e] for e in labels}
                x = p.decode(actual)
                if reverse^bit:
                    assert x[0] in truth and 0<=x[1]<1<<p.power
                    assert p.selection(*x)==actual
                else:
                    assert x is None and actual==p.selection()
    for word in range(1<<p.n):
        if word not in truth:
            try:
                p.selection(word)
            except ValueError:
                continue
            raise AssertionError("false word passed")
        for j in (0,(1<<p.power)-1,rng.randrange(1<<p.power)):
            labels = p.selection(word,j)
            assert (0 not in labels and 1 in labels and p.decode(labels)==(word,j))
    print("paired triangles",g.n//3,"vars,rows,power",p.n,len(p.clauses),p.power,
          "counts",want,"DPLL nodes",calls)
    if full_split:
        for sign in (False,True):
            system = g.program(sign)
            for v in [None]+sorted(truth):
                labels = p.selection(v)
                u = bitset(labels)
                w = system.lift(u)
                assert system.decode(w)==u
                assert (v is None)==(w==system.program.default)
                assert (((w>>(system.program.marker-1))&1)^sign)==(v is not None)


def primary():
    cases = [PathFormula(1,rows) for rows in [
        (),((1,1,1),),((1,1,1),(-1,-1,-1)),((1,1,1),(1,1,1))]]
    for p in cases:
        check(p,1731,True)
    for sign in (False,True):
        u,v = (p.contacts.program(sign).program for p in cases[-2:])
        assert u.default==v.default and u.advances(3) and v.advances(3)
    for p in cases[:2]:
        for deduce in (True,False):
            try:
                t = ChoiceCensus(p.contacts.triples,1,deduce=deduce)
            except ArithmeticError:
                assert not deduce and len(p.clauses)==1
                print("omitting blocked-flag deductions exceeded 2000 calls")
            else:
                assert t.counts==(1,len(assignments(p))<<p.power)
                print("blocked flags",deduce,"calls",t.calls)
    for signs in product((1,-1),repeat=3):
        row = tuple((i+1)*a for i,a in enumerate(signs))
        check(PathFormula(3,(row,)),47)
    for n,clauses,pad in [(3,((1,-2,3),(-2,-1,2)),1),
                          (2,((1,1,1),(-1,2,2)),3),
                          (4,((1,-2,3),(-1,-2,-3),(2,3,4),(-3,-2,-1)),4)]:
        check(PathFormula(n,clauses,pad),531)


def incumbent():
    for rows in [(),((1,1,1),),((1,1,1),(-1,-1,-1)),((1,1,1),(1,1,1))]:
        p = PathFormula(1,rows)
        for mark in (1,0):
            try:
                counts,words = solve(p.contacts.triples,mark,1731)
            except ValueError as error:
                assert error.args[0][0]=="candidate product cap"
                print("joint cap",rows,mark,error)
                continue
            assert counts==ChoiceCensus(p.contacts.triples,mark).counts
            for w in words:
                p.decode(w)
            print("joint returned",rows,mark,counts)


if __name__=="__main__":
    toys()
    primary()
    incumbent()
