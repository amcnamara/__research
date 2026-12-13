"""Count even the paths that leak through a terminal, with no buffer hint to the reader."""
from collections import Counter
from itertools import permutations,product
from random import Random

from check_all_three_addresses_on_the_fixed_pair_prism_guard import solve
from counting_prism_rotations_along_the_received_pair_cycle import CycleCensus
from one_cycle_of_paired_contacts_with_buffered_prism_flags import (
    F, Buffered, CycleContacts, PathFormula, Route, block, chain, compiled,
    toy, transposition, unrank)
from reading_triangle_choices_at_a_numbered_prism_marker import ChoiceCensus


def boundaries(n):
    tables = []
    for perm in permutations(range(n)):
        for out in range(n):
            if any(i!=out and j in (i,i+1) for i,j in enumerate(perm)):
                continue
            # Incoming source tests target perm[out]. Outgoing source tests external cover y.
            table = Counter()
            for l,r,z,y in product(range(2),repeat=4):
                for x in product(range(2),repeat=n):
                    w = (l,)+x+(r,)
                    cov = tuple(a+b for a,b in zip(w,w[1:]))
                    if max(cov)>1 or z>cov[perm[out]] or x[out]>y:
                        continue
                    if all(i==out or x[i]<=cov[j] for i,j in enumerate(perm)):
                        table[l,r,z,y,x[0],x[-1]] += 1
            for l in (0,1):
                end = l^(n%2)
                assert table[l,1-end,1,1,1-l,end] and table[0,0,0,0,0,0]
            assert any(a or b for m,t,_,_,a,b in table if not m and not t)
            tables.append(table)
    ans = len(tables),sum(map(len,tables)),min(sum(t.values()) for t in tables)
    assert ans=={4:(20,433,21),5:(115,2629,26)}[n]
    print("open segments",n,ans)


def matrices():
    assert tuple(tuple(sum(x[-1]==b for x in block(a)) for b in range(2))
                 for a in range(2))==chain(1)
    for a in (0,1):
        rows = [()]
        for k in range(1,10):
            rows = [s+x for s in rows for x in block(s[-1] if s else a)]
            for b in (0,1):
                words = [row for row in rows if row[-1]==b]
                assert len(words)==chain(k)[a][b]
                assert set(words)=={tuple(unrank(a,b,k,r)) for r in range(len(words))}
    print("all arm ranks through nine blocks")


def raw(h):
    """Independent binary walk. No compressed chain or rotation table."""
    n = h.n
    def walk(x):
        if len(x)==n:
            s = {i for i,b in enumerate(x) if b}
            if x[-1]+x[0]<=1 and all(x[h.sigma[i]] or x[h.sigma[i]-1] for i in s):
                yield s
            return
        yield from walk(x+(0,))
        if not x or not x[-1]:
            yield from walk(x+(1,))
    return list(walk(()))


def sampled(h,index,cap=65536,keep=True):
    r = Random(69182+index)
    order = list(range(len(h.triples)))
    r.shuffle(order)
    triples = [tuple((k,7-z) for k,z in enumerate(h.triples[i])) for i in order]
    return CycleCensus(triples,order.index(index),cap=cap,keep=keep),order


def checksmall(h,counts,label):
    legal = raw(h)
    choices = {tuple(sorted(h.selection(s))) for s in legal}
    assert len(choices)==len(legal)
    for inverted in (False,True):
        mark = 9*h.n+(0 if inverted else 2)
        answer,order = sampled(h,mark)
        want = counts[int(inverted)]
        if inverted:
            want = want[::-1]
        assert answer.counts==want==ChoiceCensus(h.triples,mark,budget=10000).counts
        seen = {tuple(sorted(order[i] for i in answer.selection(b,j)))
                for b in (0,1) for j in range(want[b])}
        assert choices==seen
        exact,samples = solve(h.triples,mark,94+int(inverted))
        assert exact==want and all(tuple(sorted(row)) in choices for row in samples)
        print(label,inverted,"counts",want,"width,peak,work",answer.width,answer.peak,answer.work)
    return choices


def blocked(k):
    net = Route()
    a = net.flag()
    b,c = net.exclude(net.flag(),net.flag())
    net.step(a,b,c)
    net.step(b,c)
    net.step(c,b)
    return Buffered(net,k,reverse=True)


def leakage():
    short = toy(1)
    real = [set(),{0,1},{0,2}]
    assert short.contacts.sigma[10:12]==(1,0)
    assert [short.clean_count(a) for a in real]==[16,32,32]
    clean = {tuple(sorted(short.clean_selection(a,j)))
             for a in real for j in range(short.clean_count(a))}
    legal = checksmall(short.contacts,[(37,96),(25,108)],"buffer")
    assert len(clean)==80 and len(legal-clean)==53 and clean<legal
    assert clean=={tuple(sorted(short.contacts.selection(x))) for x in raw(short.contacts)
                   if x.isdisjoint(short.tip)}
    for k in (1,4,8,18,64):
        good,bad = toy(k),blocked(k)
        assert sum(i!=j for i,j in zip(good.contacts.sigma,bad.contacts.sigma))==4
        for obj in (good,bad):
            h = obj.contacts
            factor = 2*obj.factor if obj is good else 0
            residual = None
            for inverted in (False,True):
                marker = 9*h.n+(0 if inverted else 2)
                c,order = sampled(h,marker)
                a,b = c.counts[::-1] if inverted else c.counts
                loss = F(a+b,obj.clean_base)-(1+factor)
                assert 0<loss<=obj.bound()
                if residual is not None:
                    assert loss==residual
                residual = loss
                assert a>=obj.clean_base and b>=factor*obj.clean_base
                if k>=8:
                    assert F(b,a+b)>F(9,10) if obj is good else F(b,a+b)<F(1,10)
                for bit,size in enumerate(c.counts):
                    for j in [0,size-1]:
                        s = c.selection(bit,j)
                        assert (marker in {order[e] for e in s})==bit
                if k in (1,8,18,64):
                    print(k,obj is good,inverted,"XOR",float(F(b,a+b)),
                          "width,peak",c.width,c.peak,"leak/base",float(loss))
                if obj is good and k in (8,18,64) and not inverted:
                    joined,_ = solve(h.triples,marker,94)
                    assert joined==c.counts
    try:
        ChoiceCensus(toy(8).contacts.triples,0)
    except ArithmeticError:
        print("choice census declined at 2000 branches")
    else:
        raise AssertionError("expected the explicit search cap")


def switches():
    for p in (3,4,5,6,7,12,49,256):
        h = transposition(p)
        for inv in (False,True):
            z,order = sampled(h,9*h.n+2*(not inv))
            assert (z.counts[::-1] if inv else z.counts)==(2,p-1)
            if p<=7:
                active = raw(h)
                expected = [set(),set(range(2,h.n-2,2))]+[
                    {0}|set(range(i,h.n,2)) for i in range(3,h.n-1,2)]
                assert sorted(map(sorted,expected))==sorted(map(sorted,active))
            if p==256:
                print("large transposition",z.counts,z.width,z.peak)
    checksmall(transposition(4),[(2,3)]*2,"swap")
    for n in (9,21):
        checksmall(CycleContacts.shift(n),[(1,0)]*2,"identity")
    for n in (6,8):
        h = CycleContacts.shift(n)
        for seq in product(range(2),repeat=n):
            if all(seq[i]+seq[i-1]==1 for i in range(n)):
                h.selection({j for j,b in enumerate(seq) if b})
        assert len(raw(h))==3


def paths():
    for n,rows in [(1,((1,1,1),)),(1,((1,1,1),(-1,-1,-1))),
                   (3,((1,2,3),)),(2,((1,1,-2),(-1,-1,2)))]:
        p = PathFormula(n,rows)
        obj = Buffered(p.route,1)
        base,factor,allow = obj.summary(n,len(rows),1)
        assert factor==1<<p.power
        nc = 0
        for w in range(1<<n):
            if not all(any((w>>(abs(x)-1)&1)==(x>0) for x in row) for row in rows):
                continue
            nc += 1
            active = p.active(w)
            assert obj.clean_count(active)==base*factor
            for r in [0,obj.clean_count(active)-1]:
                selected = obj.clean_selection(active,r)
                assert 9*obj.contacts.n+2 in selected and 9*obj.contacts.n not in selected
        print("clean first-true paths",n,rows,nc,obj.contacts.n,p.power)
    trial = Buffered(PathFormula(1,[(1,1,1)]).route,1).contacts
    try:
        sampled(trial,9*trial.n+2,10000,False)
    except ArithmeticError as exc:
        print("path control reached the cycle row budget",exc)
    else:
        raise AssertionError("the signed path order changed")
    p,obj = compiled(1,[(1,1,1)],1,5)
    base,factor,allow = obj.summary(1,1,1)
    assert allow==F(1,32) and obj.contacts.n==57898
    active = p.active(1)
    assert obj.clean_count(active)==factor*base
    for i in (0,obj.clean_count(active)-1):
        selected = obj.clean_selection(active,i)
        assert 9*obj.contacts.n+2 in selected and len(selected)==6*obj.contacts.n
    print("scaled",obj.contacts.n,obj.k,"activation ratio bit size",factor.numerator.bit_length(),
          "relative leakage at most",allow)


if __name__=="__main__":
    boundaries(4)
    boundaries(5)
    matrices()
    switches()
    leakage()
    paths()
