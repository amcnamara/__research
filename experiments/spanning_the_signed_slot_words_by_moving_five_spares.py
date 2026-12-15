"""Hit every affine reading of actual words on the pinned cyclic family.

Requires the public parser hypotheses, a common idle pool, and the cyclic
promise of the signed two-bank trials. No recognition of that promise.
"""
from collections import defaultdict
from functools import reduce
from itertools import combinations, permutations
from operator import xor

import reading_two_capacity_tests_on_the_same_hidden_slots as public
from acquiring_a_partial_multiplication_space_from_signed_triples import pins


def input_groups(rows):
    """Recover the signed AND legs, in the same order as public.acquire."""
    pads = pins(rows)
    assert len(pads) == 3
    scopes = defaultdict(set)
    for c in rows:
        if not any(pads.get(abs(i)) == int(i > 0) for i in c):
            e = frozenset(i for i in c if abs(i) not in pads)
            scopes[frozenset(map(abs, e))].add(e)
    pairs = {next(iter(U)) for a,U in scopes.items() if len(a)==2}
    primaries,products = set(),set()
    for a,U in scopes.items():
        if len(a)!=3 or len(U)!=1:
            continue
        c, = U
        output, = [i for i in c
                   if all(frozenset((-i,-j)) in pairs for j in c if i!=j)]
        primaries.update(a-{abs(output)})
        products.add(abs(output))
    return sorted(primaries),sorted(products)


def patterns(menus, target, stats=None):
    """Use only one blank at each idle slot until all real choices are set."""
    status,_,log = public.select(menus,target,flow=False)
    if status == 'empty':
        return [],[]
    assert status == 'verified'
    _,m,k,shifts,J = log[0]
    assert log[-1] == ('minimum',k) and len(set(J))==len(J)
    T = [{a^z for a in set(M)-public.spare(set(M))}
         for M,z in zip(menus,shifts)]
    image,edges = public.realize(set.union(*T))
    X = public.check_graph(T,edges)
    y = image(reduce(xor,shifts+J,target))
    assert X is not None and y is not None
    count = 0
    def visit(j,g,budget):
        nonlocal count
        if not 0 <= budget <= m-j:
            return
        if j == m:
            if not g:
                yield ()
            return
        count += 1
        best = public.minimum(X[j:],g)
        if best is None or len(best)>budget:
            return
        # Tightness of the minimum at the root forbids strict slack here.
        assert len(best)==budget
        for a in [None]+sorted(T[j]):
            for tail in visit(j+1, g if a is None else g^edges[a],
                              budget-int(a is not None)):
                yield (None if a is None else a^shifts[j],)+tail
    out = list(visit(0,y,k))
    if stats is not None:
        stats.update(cost=count,patterns=len(out),spares=len(J))
    return [(p,tuple(shifts)) for p in out],sorted(J)


def moves(n,r):
    base = list(range(n))
    for k in range(min(n,r)+1):
        for I in combinations(base,k):
            for perm in permutations(I):
                if any(i==j for i,j in zip(I,perm)):
                    continue
                p = base.copy()
                for i,j in zip(I,perm):
                    p[i] = j
                yield k,tuple(p)


def fill(p,z,ordered):
    it = iter(ordered)
    t = [a if a is not None else v^next(it) for a,v in zip(p,z)]
    assert not list(it)
    return t


def samples(menus,y,lift,r=5,stats=None):
    partial,J = patterns(menus,y,stats)
    for k,perm in moves(len(J),r):
        for i,(p,z) in enumerate(partial):
            t = fill(p,z,(J[j] for j in perm))
            assert reduce(xor,t)==y
            w = lift(sum(U[v] for U,v in zip(menus,t)))
            assert w is not None
            yield k,i,w


def lifted(rows,keys,words):
    """Evaluate every deterministic gate once on a whole batch of words."""
    pads = pins(rows)
    width = (1<<len(words))-1
    bits = {i:width*v for i,v in pads.items()}
    bits.update({v:sum(((w>>i)&1)<<j for j,w in enumerate(words))
                 for i,v in enumerate(keys)})
    def literal(a):
        return bits[abs(a)]^(width if a<0 else 0)
    pending = defaultdict(set)
    for c in rows:
        if not pads.keys().isdisjoint(map(abs,c)):
            continue
        pending[tuple(sorted(map(abs,c)))].add(c)
    waits = defaultdict(list)
    todo = []
    for scope,S in pending.items():
        if len(S)==1:
            row, = S
            out, = [i for i in row if abs(i) not in keys]
            a,b = [-i for i in row if i!=out]
            bits[abs(out)] = (literal(a)&literal(b))^(width if out<0 else 0)
        else:
            assert len(S)==4
            rhs, = {1^(sum(i<0 for i in row)&1) for row in S}
            todo.append((scope,rhs))
    while todo:
        scope,rhs = todo.pop()
        free = [i for i in scope if i not in bits]
        if not free:
            assert reduce(xor,(bits[i] for i in scope))==width*rhs
        elif len(free)==1:
            i, = free
            bits[i] = reduce(xor,(bits[j] for j in scope if j!=i),width*rhs)
            todo.extend(waits.pop(i,[]))
        else:
            for i in free:
                waits[i].append((scope,rhs))
    assert not waits and all((literal(a)|literal(b)|literal(c))==width
                             for a,b,c in rows)
    return bits


def cover(rows,r=5):
    rows = tuple(map(tuple,rows))
    n,F,expand,_,free = public.acquire(rows)
    assert not free
    keys,_ = input_groups(rows)
    assert len(keys)==n
    menus,y,lift = public.choices(n,F)
    stats = {}
    tagged = list(samples(menus,y,lift,r,stats))
    words = [v for _,_,v in tagged]
    assert len(set(words))==len(words)
    if not words:
        return [],{},keys,stats
    cols = lifted(rows,keys,words)
    for i in [0,len(words)-1]:
        assert expand(words[i])=={v:(u>>i)&1 for v,u in cols.items()}
    return tagged,cols,keys,stats


def answers(size,cols,query,constant=0):
    """Return indices for the attainable bits. Each indexes a checked word."""
    M = (1<<size)-1
    v = reduce(xor,(cols[q] for q in query),M*constant)
    return {b:(a&-a).bit_length()-1 for b,a in enumerate((M^v,v)) if a}

def pivots(cols,names,N,mask=None):
    """Leftmost independent word indices and separating readings.

    Each separating test is an affine function of the requested old names.
    Its first hit on the supplied order is its pivot, so discarding all
    later words loses that attainable answer.
    """
    if mask is None:
        mask = (1<<N)-1
    basis,chosen = {},[]
    for a in [0]+list(names):
        f = mask if a==0 else (cols[a]&mask)
        code = 1<<len(chosen)
        while f:
            j = (f&-f).bit_length()-1
            if j not in basis:
                chosen.append(a)
                basis[j] = f,code
                break
            v,u = basis[j]
            f ^= v
            code ^= u
    for j in sorted(basis):
        v,c = basis[j]
        names = [a for i,a in enumerate(chosen) if (c>>i)&1]
        coef = [a for a in names if a]
        offset = int(0 in names)
        assert (reduce(xor,(cols[a] for a in coef),mask*offset)&mask)==v
        yield j,coef,offset
