"""Squared-budget acquisition, including an arbitrary initial pin set on the outside."""

from collections import Counter
from functools import cache
from itertools import product
from math import prod
from random import Random
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import (
    BranchExtension, balanced, components, excess, restrictions)
from check_component_branches_of_the_signed_prism_guard import (
    ComponentPair, LatePair, branch_measure, forward, scramble, truth)
from conditional_implication_moments import restrict
from numbered_measurements_for_unbalanced_prism_guards import cell, fano
from paying_for_unbalanced_branches_of_a_signed_prism_guard import (
    CombinedExtension, CombinedPair, budget, price)


def instance(h,negative):
    """m bottom cells, nested switches of arities 3 and size ratios 3:1:1 or 1:1:1."""
    m = 5**h
    rows = [c for j in range(m) for c in cell(j)]
    n = 9*m

    def build(base,t,wide=False,root=False):
        nonlocal n
        if t==1:
            return
        n += 1
        s = n
        for j in range(base,base+t):
            x = 9*j+1
            if root and j==0:
                rows.extend((s,x+k,x+k+1) for k in (0,3,6))
            elif root and j==m-1:
                rows.extend((-s,x+k if not (k or negative) else -(x+k),-(x+k+1))
                            for k in (0,3,6))
            else:
                rows.extend(((s,x,x+1),(-s,-(x+3),-(x+4))))
        if wide:
            for d in range(3):
                build(base+d*(t//3),t//3)
        else:
            k = t//5
            build(base,3*k,True)
            build(base+3*k,k)
            build(base+4*k,k)
    build(0,m,root=True)
    return n,tuple(rows)


def direct_count(h,negative):
    """Independent reference with cell boundaries supplied. No signed branch calls."""
    total = 5**h
    support = truth(9,cell(),0)
    assert len(support)==42
    assert all({0,7}<={(w>>i)&7 for i in (0,3,6)} for w in support)

    @cache
    def count(base,t,wide,ancestors):
        if t==1:
            z = ancestors[0]
            positive = negative_pair = ()
            if base==0:
                positive = (0,3,6) if z==0 else ()
            elif base==total-1:
                negative_pair = (0,3,6) if z==1 else ()
            path = ancestors[1:] if base in (0,total-1) else ancestors
            if 0 in path:
                positive += (0,)
            if 1 in path:
                negative_pair += (3,)
            flip = int(base==total-1 and not negative)
            return sum(all((w>>p)&3 for p in positive) and
                       all((((w^flip)>>p)&3)!=3 for p in negative_pair) for w in support)
        if wide:
            k = t//3
            parts = tuple((base+j*k,k,False) for j in range(3))
        else:
            k = t//5
            parts = ((base,3*k,True),(base+3*k,k,False),(base+4*k,k,False))
        return sum(prod(count(*part,ancestors+(b,)) for part in parts) for b in range(2))

    return count(0,total,False,())


def root_cost(n,rows,first):
    assert len(components(rows))==1
    assert len(set(frozenset(map(abs,row)) for row in rows))==len(rows)
    assert all(len(set(map(abs,row)))==len(row)==3 for row in rows)
    assert {t for row in rows for t in row}==set(range(1,n+1))|set(range(-n,0))
    # All roots in the two smaller sizes. The large run directly checks the actual choice.
    retained = []
    for x in range(1,n+1) if n<300 else (first,):
        parts = restrictions(rows,x)
        assert not balanced(parts,len(rows))
        if price(parts)<budget(len(rows)):
            retained.append(x)
    assert retained==[first]
    return tuple(sorted(excess(c) for c in restrictions(rows,first)[0]))


def checks_at_height(h,negative):
    n,rows = instance(h,negative)
    answers = direct_count(h,negative)
    assert bool(answers)!=negative
    signed,labels = scramble(n,rows)
    root = labels[9*5**h+1]
    costs = root_cost(n,signed,abs(root))
    base = (0,None)
    if h<3:
        r = forward(n,signed,not negative)
        try:
            ComponentPair(r)
        except ValueError as err:
            assert "no balanced variable" in str(err)
        else:
            raise AssertionError("earlier reader passed")
        p = CombinedPair(r)
        assert p.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in signed)
        assert isinstance(p.other,CombinedExtension)
        if h==1:
            try:
                LatePair(r)
            except ValueError as err:
                assert "no certified split" in str(err)
            else:
                raise AssertionError("unexpected free half")
        quota = branch_measure(r)
        assert quota[0]>quota[1]
        base = (len(r.triples),quota)
        tree = p.other
    else:
        tree = CombinedExtension(SimpleNamespace(n=n,clauses=signed))
    assert len(tree.roots)==1 and tree.nodes[tree.roots[0]][0]==abs(root)
    assert tree.solve({abs(root):int(root<0)}) is None
    out = tree.solve({})
    assert (out is None)==negative
    if out:
        raw = tuple(out[abs(x)-1]^(x<0) for x in labels[1:])
        assert all(any(raw[abs(t)-1]==(t>0) for t in row) for row in rows)
        if h<3:
            selection = p.g.lift(p.g.complete(out))
            assert (r.marker in selection)^r.inverted
            assert all(len({r.triples[x][j] for x in selection})==len(selection)
                       for j in range(3))
    print("height, negative, inputs, clauses, first costs, independent count, labels/pins, work",
          h,negative,n,len(rows),costs,answers,base,tree.stats,flush=True)


def intact():
    # Exhaust every assignment or omission of up to two outside ancestors
    # at a protected five-cell subtree with one top exceptional end, or none.
    n,whole = instance(2,False)
    cores = [tuple(range(9*j+1,9*(j+5)+1)) for j in range(0,25,5)]
    tested = 0
    for core in cores:
        private = set(core)
        for x in range(226,n+1):
            cells = {abs(lit) for c in whole if x in c or -x in c
                     for lit in c if abs(lit)!=x}
            if cells<=private:
                private.add(x)
        inside = tuple(c for c in whole if any(abs(x) in private for x in c))
        ancestors = sorted({abs(x) for c in inside for x in c}-private)
        assert len(private)==47 and len(ancestors) in (1,2)
        for pattern in product((None,0,1),repeat=len(ancestors)):
            pins = {x:b for x,b in zip(ancestors,pattern) if b is not None}
            reduced = restrict(inside,pins)
            assert len(components(reduced))==1
            for x in private:
                parts = restrictions(reduced,x)
                assert not balanced(parts,excess(reduced))
                if len(pins)<len(ancestors):
                    assert all(len(f)==1 for f in parts)
                tested += 1
    print("protected subtree restrictions",tested,flush=True)


def pins():
    rng = Random(7718)
    tested = words = refused = 0
    for n,rows in [(7,fano(False)),(7,fano(True)),(9,cell()),(4,()),(4,((),)),
                   (4,((1,2,3),(-1,-2,-3),(-1,),(2,),(-3,))),
                   (4,((1,2,3),(-1,-2,-3),(1,),(-1,)))]:
        g = SimpleNamespace(n=n,clauses=rows)
        d = CombinedExtension(g)
        expected = truth(n,rows,0)
        got = [sum(b<<i for i,b in enumerate(bits)) for bits in d.inputs()]
        assert set(got)==expected and len(got)==len(expected)
        words += len(got)
        for pattern in product((None,0,1),repeat=n):
            query = {i+1:b for i,b in enumerate(pattern) if b is not None}
            allowed = {w for w in expected if all(((w>>(k-1))&1)==b for k,b in query.items())}
            result = d.solve(query)
            if result is None:
                assert not allowed
            else:
                assert sum(b<<i for i,b in enumerate(result)) in allowed
            tested += 1
    for n in range(3,9):
        for _ in range(16):
            # Keep an earlier balanced result if a new tie leads to refusal.
            extra = tuple(tuple(i*rng.choice((-1,1))
                               for i in rng.sample(range(1,n+1),rng.randrange(1,n+1)))
                          for _ in range(rng.randrange(11)))
            rows = ((1,2,3),(-1,-2,-3))+extra
            rec = forward(n,rows,None)
            try:
                old = ComponentPair(rec).other
            except ValueError:
                old = None
            try:
                tree = CombinedPair(rec).other
            except ValueError as err:
                assert old is None and "no strict combined drop" in str(err)
                refused += 1
                continue
            actual = list(tree.inputs())
            assert len(set(actual))==len(actual)==len(truth(n,rows,0))
            words += len(actual)
            if old:
                assert isinstance(tree,BranchExtension)
    print("all pin replies, words and random declines",tested,words,refused,flush=True)


def refusal():
    rows = tuple(tuple(sign*i for i in c)
                 for c in product(range(1,5),range(5,9),range(9,13))
                 for sign in (1,-1))
    assert truth(12,rows,0)
    assert all(price(restrictions(rows,i))>=budget(len(rows)) for i in range(1,13))
    try:
        CombinedPair(forward(12,rows,False))
    except ValueError as err:
        assert "no strict combined drop" in str(err)
    else:
        raise AssertionError("larger cell passed the combined test")
    print("decline on 4-by-4-by-4 cell",len(rows),flush=True)


if __name__=="__main__":
    refusal()
    intact()
    pins()
    for level,sign in product(range(1,4),(False,True)):
        checks_at_height(level,sign)
