"""Derive missing terminal pairs from public incidence rows over F3.

The input to joint() includes neither a square layout, the trial key
permutation, a graphic template nor a list of allowed pairs. Failure of a
sufficient test is an exception here: this is an audit on a fixed family.
"""
from collections import defaultdict
from itertools import product
from random import Random

import networkx as nx
import finding_a_cover_by_one_ternary_equation_per_square as f
from checking_the_signed_ternary_square_witness import printed_rows, transformed
from a_missing_pair_in_the_cubic_ternary_space import Piece, member
from ternary_cubic_closure_after_the_signed_choice_totals import (
    get, Closure, both, requested_index, literal_score, force,
)
from lifting_a_signed_reading_over_a_cactus_of_square_pieces import (
    ring, tree, read, chain, grid,
)


def order(E,e):
    # All bridges after cutting the requested seam separate its ends.
    G = nx.Graph((u,v,dict(i=i)) for i,(u,v,_) in enumerate(E) if i!=e)
    assert nx.is_connected(G) and len(G.edges)==len(E)-1
    bridges = {G[u][v]['i'] for u,v in nx.bridges(G)}
    assert bridges
    G.remove_edges_from(E[i][:2] for i in bridges)
    first,last = E[e][:2]
    j = e
    for _ in range(len(bridges)+1):
        S = nx.node_connected_component(G,first)
        if last in S:
            yield S,j,e
            assert not bridges
            return
        k, = [i for i in bridges if any(p in S for p in E[i][:2])]
        bridges.remove(k)
        yield S,j,k
        j = k
        first, = [p for p in E[j][:2] if p not in S]
    raise ValueError("no return")


def conserved(E,S,left,right):
    # A nonzero signed sum of vertex rows kills every internal slope.
    neighbors = defaultdict(list)
    for e,(u,v,_) in enumerate(E):
        if u in S and v in S:
            p = f.perm(E,e)
            s = (p[0]-p[1])%3
            neighbors[u].append((v,s))
            neighbors[v].append((u,s))
    Q = [min(S)]
    w = {Q[0]:1}
    for u in Q:
        for v,s in neighbors[u]:
            if v not in w:
                Q.append(v)
                w[v] = w[u]*s%3
            elif w[v]!=w[u]*s%3:
                return None
    assert set(w)==S
    offset = 0
    coeff = {}
    for e,(u,v,_) in enumerate(E):
        p = f.perm(E,e)
        offset += w.get(v,0)*p[0]
        a = (w.get(u,0)+w.get(v,0)*(p[1]-p[0]))%3
        if a:
            coeff[e] = a
    assert set(coeff)=={left,right}
    return {(x,(-offset-x*coeff[left])*coeff[right]%3) for x in range(3)}


def verify(E,S,J):
    for u in S:
        col = []
        for a,b,G in E:
            if u==a or u==b:
                c, = [t[int(u==b)] for t,y in G.items() if y in J]
                col.append(c)
        assert sorted(col)==[0,1,2]


def slot(E,i,c):
    return E[i][2][c,f.perm(E,i)[c]]


def lift(E,S,D,left,right,values):
    # Reuse the single-end basis comparison for actual positive lifts only.
    A = [d for d in D if E[d[0][0]][0] in S]
    assert len(A)*4==len(S)
    rows = list(f.port_rows(E,A))
    C,L = f.equations(rows)
    I,_ = f.choose(C+[f.L(left+1)],L)
    assert len(I)==len(A)
    solutions = {}
    for x,y in sorted(values):
        p = f.solution(C+[L[i] for i in I]+[f.plus(f.L(left+1),f.L(0,-x))])
        assert p is not None
        J = {slot(E,left,x),slot(E,right,y)}
        for (inside,ports,h),terms in zip(A,rows):
            t = f.STATES[tuple(f.value(r,p) for r in terms)]
            for i,e in enumerate(inside):
                J.add(slot(E,e,h[2+i//2].index(t[i])))
            for e in ports:
                J.add(slot(E,e,f.value(f.L(e+1),p)))
        assert f.value(f.L(right+1),p)==y
        verify(E,S,J)
        solutions[x,y] = J
    return solutions


def nonlinear(E,S,j,k):
    B = Piece(E,S)
    P = B.native(3)
    assert P.n-len(P.tab)==44
    W,counts,trials = B.options(P)
    proof = {}
    for a,b in product(range(3),repeat=2):
        pair = [(j,a),(k,b)]
        empty = member(P,3,B.tests(pair,False))
        t = (a,b) if B.ends==[j,k] else (b,a)
        assert (t not in W)==empty
        if not empty:
            verify(E,S,W[t])
            proof[a,b] = W[t]
        else:
            assert not member(B.native(2),2,B.tests(pair,False))
            U = Piece(E,S,pair)
            for fun in (U.native,U.slopes):
                assert 1 not in fun(2).tab and 1 in fun(3).tab
    assert len(proof)==8 and sum(counts.values())==44
    return proof,trials


def joint(C,key):
    M = f.RainbowSource(C)
    trial = requested_index(M,key)
    sides,E = f.identify(M.triples)
    e, = [i for i,(_,_,G) in enumerate(E) if trial in G.values()]
    D = f.squares(sides,E)
    assert D
    path = {(a,a):set() for a in range(3)}
    sizes = []
    nonlinear_cost = []
    for S,j,k in order(E,e):
        values = conserved(E,S,j,k)
        if values is None:
            table,count = nonlinear(E,S,j,k)
            nonlinear_cost.append(count)
        else:
            table = lift(E,S,D,j,k,values)
        sizes.append((len(S),len(table)))
        # Every missing composite pair has three certified exclusions,
        # one at each intermediate colour. See MissingTerminalPair.splice.
        new = {}
        for a,c in product(range(3),repeat=2):
            for b in range(3):
                if (a,b) in path and (b,c) in table:
                    new[a,c] = path[a,b]|table[b,c]
                    break
            else:
                assert all((a,b) not in path or (b,c) not in table for b in range(3))
        path = new
    out = {}
    for (x,_),index in E[e][2].items():
        if (x,x) not in path:
            continue
        W = M.old_word(path[x,x],pay=False)
        assert index in path[x,x] and not literal_score(C,W)
        out[index] = W
    assert len(nonlinear_cost)==1
    print('public',len(C),key,sizes,nonlinear_cost,sorted(out),flush=True)
    return M,out


def tests(fun,k,seed):
    T = fun(k)
    C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
    M,out = joint(C,K[4])
    for i in range(3):
        literal = K[3*i+1]
        j = requested_index(M,literal)
        assert (j in out)==(i!=1)
        if i!=1:
            W = out[j]
            X = W|{len(W)+1:0,len(W)+2:1}
            assert not literal_score(force(C,literal),X)
            assert literal_score(force(C,K[4]),X)==1
        if fun is ring and k==1:
            old = read(C,literal,[])
            assert bool(old)==(i!=1) and old is not None
    if fun is tree and k==3:
        # Equal clause count, sign seed, first row, named pin, opposite answer.
        other = chain(grid(4),2,6,0)
        C2,K2 = transformed(printed_rows(len(other)//3,other),Random(seed))
        assert len(C)==len(C2)==2880 and C!=C2 and C[0]==C2[0] and K[4]==K2[4]
        W = read(C2,K[4],[])
        assert W
        X = W|{len(W)+1:0,len(W)+2:1}
        assert not literal_score(force(C2,K[4]),X)
        loss = literal_score(force(C,K[4]),X)
        assert loss
        print('same name',K[4],'loss',loss,flush=True)
    if fun is ring and k==1:
        _,_,M,_,_,_,F,Y,N = get(T,1,seed)
        A = Closure(F.shape[1]-1,2,[(a,a,1) for a in Y@F%3],True)
        B = Closure(N.shape[1]-1,2,both(M.triples,N))
        print('global',A.summary(),B.summary(),flush=True)
        assert (A.n,len(A.tab),B.n,len(B.tab))==(406,156,1596,833)
        assert 1 not in A.tab and 1 not in B.tab


if __name__=='__main__':
    assert __debug__
    for fun,k in ((ring,1),(ring,2),(ring,8),(tree,3),(tree,7)):
        for seed in (37,38):
            tests(fun,k,seed)
