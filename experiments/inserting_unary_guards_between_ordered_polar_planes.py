"""Price the extra affine tests at a fixed ordered basis of polar forms.

Rows are squarefree polynomials wanted zero. The polar list is in *suffix
first* order, containing only their quadratic monomials. No affine parts,
true word, extra-row indices or matching flag chart are supplied.
"""
from typing import NamedTuple

from certifying_the_original_guard_order_before_witness_search import (
    Certificate, check, data, product, write)
from choosing_two_affine_factors_by_their_common_difference import (
    add, apply, basis, insert, kernel, pack, solver, units, unpack)
from keeping_an_extra_test_live_on_mixed_quadratic_rows import evaluate
from one_guard_readouts_by_binary_group_products import find


class Lift(NamedTuple):
    chart: Certificate
    # Selector masks of pure affine rows in the original equations.
    outputs: tuple
    # In the chart, these are truth bits required to equal one.
    tests: tuple
    flags: tuple


def polar(f):
    return {t for t in f if t.bit_count()==2}


def plane(n,p):
    return basis(sum(t^x for t in p if t&x) for x in units(n))


def fill(n,rows,polars):
    F,word,cols=data(n,rows)
    P,_,_=data(n,polars)
    if any(polar(p)!=p for p in P):
        raise ValueError("polar inputs must have only degree-two terms")
    lift=solver(cols)[0]
    pc=[word(polar(f)) for f in F]
    pre,relations=solver(pc)
    if (len(cols)-len(relations)!=len(P) or solver([word(p) for p in P])[1]
            or any(pre(word(p)) is None for p in P)):
        return
    # A is the space of affine normals. H permits a constant-one row as well.
    H=[pack(add(F,v)) for v in relations]
    A=basis(a>>1 for a in H)
    W=[]
    known={}
    normals=[]
    path=[]
    expected=int(lift(word({0})) is not None)

    def insert_row(f,Q):
        v=next(t for t in kernel(n,normals)
               if any((t&q).bit_count()%2 for q in Q))
        path.append((f,v))
        normals.extend(Q)

    def intersect():
        # Accumulate only the fresh directions of A intersect W.
        fresh=[]
        for v in solver(W+A)[1]:
            a=apply(A,v>>len(W))
            if insert(known,a) is not None:
                fresh.append(a)
        return fresh

    def unary(a):
        f=unpack(2*a)
        if lift(word(f)) is None:
            f.add(0)
        assert lift(word(f)) is not None
        insert_row(f,[a])

    for p in P:
        Q=plane(n,p)
        if len(Q)!=2:
            return
        q,r=Q
        for b in range(4):
            g=product(unpack(2*q+(b&1)),unpack(2*r+(b>>1)))
            if polar(g)==p and lift(word(g)) is not None:
                break
        else:
            return
        B=basis(W+Q)
        d=len(B)-len(W)
        if d==0:
            return
        W=B
        fresh=intersect()
        assert len(fresh)<=d
        expected+=len(fresh)==d
        for a in fresh[:d-1]:
            unary(a)
        insert_row(g,Q)
    for a in A:
        if insert(known,a) is not None:
            unary(a)
    chart=write(n,word,cols,path)
    assert check(n,F,expected,chart) and len(chart.extra)==expected
    # Complete the chart using only affine equations, which can be mixed
    # combinations of the input rows even when the chart extras are not.
    piv={}
    for mask in chart.selectors:
        insert(piv,apply(cols,mask))
    out=tuple(v for v in relations if insert(piv,apply(cols,v)) is not None)
    assert len(out)==expected
    names=solver([v>>1 for v in chart.flags])[0]
    tests=[]
    for v in out:
        a=pack(add(F,v))
        t=names(a>>1)
        tests.append((t,1^a^apply(chart.flags,t)))
    flags=tuple((t>>1,1^(t&1)) for t in chart.activations)
    return Lift(chart,out,tuple(tests),flags)


def sample(n,F,w,draw=None):
    """One ordered group-product trial after certification, with verification."""
    opts={} if draw is None else {"draw":draw}
    y=find(w.flags,w.tests,**opts)
    if y is None:
        return
    # Convert flag values back to the original variables.
    G=w.chart.flags
    offset=sum((v&1)<<i for i,v in enumerate(G))
    columns=[sum(((v>>1)&x!=0)<<i for i,v in enumerate(G)) for x in units(n)]
    x=solver(columns)[0](y^offset)
    assert x is not None and not any(evaluate(f,x) for f in F)
    return x
