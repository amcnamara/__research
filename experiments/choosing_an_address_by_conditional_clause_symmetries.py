"""One common separating address by a shift which can depend on controls.

The input is just a proper CNF. Determine all its local tables on
inclusion-maximal scopes. Impose enough linear identities on a pointwise
shift that it always preserves the answers on these tables. A suitable
shift sends either of the two words to the other and complements one
known raw position. One free parity on failure. No promise is checked.
"""
from collections import Counter, defaultdict
from itertools import combinations

from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import shorten


def pivot(W, row, extra=None):
    """Add a sparse equation over F2, optionally as a temporary assumption."""
    target = W if extra is None else extra
    row = set(row)
    while row:
        k = max(row)
        if k in W:
            row ^= W[k]
        elif k in target:
            row ^= target[k]
        else:
            target[k] = row
            return k


def inconsistent(W, names, a):
    trial = {}
    for j,v in enumerate(names):
        if pivot(W,{v,0} if a>>j&1 else {v},trial)==0:
            return True
    return False


def local(n, source):
    """All clauses under each maximal scope. Recover also the affine hulls."""
    assert all(len(c)==len(set(map(abs,c)))==3 and
               all(1<=abs(v)<=n for v in c) for c in source)
    pairs,triples=shorten(source)
    counts=Counter(abs(v) for c in pairs for v in c)
    tables=defaultdict(list)
    for c in pairs | triples:
        tables[tuple(map(abs,c))].append(c)
    hidden={p for m in tables if len(m)==3 for p in combinations(m,2)}
    W={}
    full=[]
    for m,rows in sorted(tables.items()):
        if m in hidden:
            continue
        if len(m)==3:
            rows=rows+[r for p in combinations(m,2) for r in tables.get(p,())]
        allowed={z for z in range(1<<len(m)) if
                 all(any((z>>m.index(abs(v))&1)^(v<0) for v in c) for c in rows)}
        if not allowed:
            return
        full.append((m,allowed))
        for e in range(1,1<<len(m)):
            vals={(e&z).bit_count()&1 for z in allowed}
            if len(vals)==1:
                eq={v for j,v in enumerate(m) if e>>j&1}
                if 1 in vals:
                    eq.add(0)
                if pivot(W,eq)==0:
                    return
    kept=[(m,R) for m,R in full if
          any(z not in R and not inconsistent(W,m,z) for z in range(1<<len(m)))]
    return W,full,kept,counts


def tests(m,R,C):
    """On a fixed control pattern, annihilator of the allowed shifts."""
    pinned=sum(1<<j for j,v in enumerate(m) if v in C)
    for pattern in sorted({a&pinned for a in R}):
        slice_={a for a in R if a&pinned==pattern}
        g=[d for d in range(1<<len(m)) if not d&pinned and
           all(a^d in slice_ for a in slice_)]
        seen={v:pattern>>j&1 for j,v in enumerate(m) if v in C}
        for e in range(1,1<<len(m)):
            if e&pinned or any((d&e).bit_count()&1 for d in g):
                continue
            yield {v for j,v in enumerate(m) if e>>j&1},seen


def select(n,data,C):
    A,full,kept,_=data
    # Parameter (i,z) is the coefficient of control z in the flip of
    # variable i. Zero in the second slot denotes its constant term.
    deps={i:{0} for i in range(1,n+1) if i not in C}
    for m,_ in full:
        for i in m:
            if i not in C:
                deps[i].update(C.intersection(m))
    W={}

    def impose(names,pins):
        equations=defaultdict(set)
        for v in names:
            if v not in deps:
                continue
            for z in deps[v]:
                if z in pins:
                    if pins[z]:
                        equations[0].add((v,z))
                else:
                    equations[z].add((v,z))
        for row in equations.values():
            pivot(W,row)

    for row in A.values():
        impose(row,{})
    for m,R in kept:
        for names,pins in tests(m,R,C):
            impose(names,pins)

    for i in sorted(deps,key=lambda z:(len(deps[z]),z)):
        trial={}
        for z in deps[i]-{0}:
            pivot(W,{(i,z)},trial)
        k=pivot(W,{(i,0),(0,0)},trial)
        if k==(0,0):
            continue
        # Back-substitute for the explicit symmetry. Only i is needed.
        live={(0,0)}
        for k,row in sorted((W|trial).items()):
            if len(live.intersection(row))&1:
                live.add(k)
        live.remove((0,0))
        assert (i,0) in live and all((i,z) not in live for z in deps[i]-{0})
        return i,live


def offer(n,source,info):
    data=local(n,source)
    if data is None:
        return
    A,full,kept,count=data
    info.update(affine=len(A),scopes=len(full),needed=len(kept))
    classes=[(None,set())]
    classes.extend((rank,{v for v,k in count.items() if k==rank})
                   for rank in sorted(set(count.values()),reverse=True))
    classes.extend((("one",v),{v}) for v in sorted(count))
    for rank,C in classes:
        answer=select(n,data,C)
        if answer is not None:
            i,terms=answer
            info.update(rank=rank,controls=len(C),offsets=sum(not z for _,z in terms),
                        slopes=sum(bool(z) for _,z in terms))
            return i,terms


def propose(n,source,bits,info):
    result=offer(n,source,info)
    return Cut(1<<(result[0]-1) if result else bits(n),(),0)


def apply(terms,x):
    y=x
    for i,z in terms:
        if not z or x>>(z-1)&1:
            y ^= 1<<(i-1)
    return y
