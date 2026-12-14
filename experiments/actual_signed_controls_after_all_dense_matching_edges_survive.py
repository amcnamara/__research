"""Signed controls, with no supplied slot chart or group data.

The exhibited primary shear is inside slots. The signed parser receives a
global row mix, shuffled identifiers and independent changes of sign. A
separate dense experiment changes the entire space of menu differences.
"""
from functools import reduce
from operator import xor
from random import Random

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,acquire,calls,controls,lift,packet,probe,score,values)
from choosing_a_parity_branch_on_mixed_pigeonhole_guards import encode
from collapsing_recovered_choice_groups_after_the_two_cut_checks import solve
from forcing_matching_marks_with_an_odd_ring_after_removing_periods import four
from listing_dense_vertex_rows_by_packing_public_columns import (
    basis,bits,solver,sum_at)
from nonrooted_choices_on_faces_and_cubic_graphs import rows
from regular_choices_with_all_matching_edges_live import blow,menus


def chart(M,y,sign):
    n,F=rows(M,y)
    rng=Random(37)
    blocks=[]
    for T in M:
        a=len(blocks)
        w=len(T)-1
        for j in range(w):
            f={1<<(a+j)}
            if j<w-1:
                f.add(1<<(a+j+1))
            if rng.randrange(2):
                f.add(0)
            blocks.append(f)

    def substitute(z):
        if not z:
            return {0}
        if z.bit_count()==1:
            return blocks[z.bit_length()-1]
        i,j=bits(z)
        g=set()
        for a in blocks[i]:
            for b in blocks[j]:
                g^={a|b}
        return g
    H=[reduce(xor,(substitute(z) for z in f),set()) for f in F]
    C,mark,P=encode(n,[f.copy() for f in H],sign,14,with_primary=True)
    return n,F,blocks,H,C,mark,P


def fast(n,F):
    """Obtain a verified direct display on bounded sparse supports."""
    joins=[set() for _ in range(n)]
    terms=sorted(set().union(*F))
    where={z:1<<j for j,z in enumerate(terms)}
    for z in terms:
        if z.bit_count()==2:
            i,j=bits(z)
            joins[i].add(j)
            joins[j].add(i)
    rows=basis(sum(where[z] for z in f) for f in F)
    def local(I):
        return [sum_at(rows,h) for h in solver([r&~I for r in rows])[1]]
    A=local(sum(w for z,w in where.items() if z.bit_count()<=1))
    G=A.copy()
    remaining=set(range(n))
    M=[]
    while remaining:
        j=min(remaining)
        todo=[j]
        remaining.remove(j)
        for b in todo:
            for i in sorted(joins[b]&remaining):
                remaining.remove(i)
                todo.append(i)
        assert len(todo)<=10
        support=sum(1<<i for i in todo)
        L=local(sum(w for z,w in where.items() if z&~support==0))
        G.extend(L)
        table={}
        for val in range(1<<len(todo)):
            x=sum(1<<todo[i] for i in bits(val))
            at=where.get(0,0)
            for i in bits(x):
                for j in bits(x):
                    at|=where.get((1<<i)|(1<<j),0)
            if all((f&at).bit_count()%2==0 for f in L):
                t=at^where.get(0,0)
                key=sum(((a&t).bit_count()%2)<<j for j,a in enumerate(A))
                table[key]=x
        assert len(table)==len(todo)+1
        M.append(table)
    assert len(basis(G))==len(rows)
    y=sum(int(bool(a&where.get(0,0)))<<j for j,a in enumerate(A))
    return M,y


def blind(C):
    n,F,expand,gates,free=acquire(C)
    assert not free
    M,y=fast(n,F)
    status,choice,log=solve([set(T) for T in M],y)
    print("dense",n,len(F),len(C),gates,log,flush=True)
    if choice is None:
        return status,None,expand
    word=sum(T[c] for T,c in zip(M,choice))
    assert not values(F,word)
    W=expand(word)
    assert not score(C,W)
    return status,W,expand


def compare(sign):
    N,E,_=blow(*four(),[3]*6)
    M=menus(N,E)
    for y in (2,3):
        n,F,B,H,C,mark,P=chart(M,y,sign)
        status,W,expand=blind(C)
        if y==2:
            assert status=="verified"
            u=lift(P,W)
            x=values(B,u)
            assert not values(F,x) and not values(H,u)
            sel=Selector(W,C,sign)
            j=2*len(W)
            assert sel.variables[j:j+2]==bytes((1-sign,sign))
            probe(Field(sel.Q),sel)
            last=sel.variables[j+1]
            loss=0
        else:
            assert status=="empty" and values(F,x) and values(H,u)
            key={abs(a):((u>>i)&1)^int(a<0) for i,a in enumerate(P)}
            v=sum(key[a]<<i for i,a in enumerate(sorted(key)))
            bad=expand(v)
            loss=score(C,bad)
            assert lift(P,bad)==u and loss
        print("answer",sign,y,status,x,u,loss,flush=True)
    return last


if __name__=="__main__":
    controls()
    calls(packet(),[compare(s) for s in (0,1)])
