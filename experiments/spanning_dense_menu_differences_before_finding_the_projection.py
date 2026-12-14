"""Find a spanning choice of menu differences, allowing a small quotient.

No graph, marked subspace or original labeling enters. Common independence
is df9dc63eb. The final closure uses the partial-transversal rank formula.
"""
from collections import Counter,deque
from functools import reduce
from itertools import combinations
from operator import xor

from selecting_two_independent_families_of_hidden_triple_factors import (
    basis,common,solver)


def split(m,V,I):
    """Close under dependencies starting from every unrepresented menu."""
    selected=[V[j][0] for j in I]
    coord=solver([V[j][1] for j in I])[0]
    choices=[[] for _ in range(m)]
    for i,d,_,_ in V:
        choices[i].append(d)
    reached=set(range(m))-set(selected)
    todo=deque(sorted(reached))
    while todo:
        for d in choices[todo.popleft()]:
            z=coord(d)
            assert z is not None
            while z:
                k=(z&-z).bit_length()-1
                z^=1<<k
                if selected[k] not in reached:
                    reached.add(selected[k])
                    todo.append(selected[k])
    J=sorted(set(range(m))-reached)
    A=[j for j in I if V[j][0] in reached]
    assert len(A)==len(basis(d for i,d,_,_ in V if i in reached))
    return J,A


def prepare(M,*,limit=None):
    T=[sorted(set(A)) for A in M]
    if not all(T):
        return lambda y:None,["local"]
    if limit is None:
        limit=max(4,sum(map(len,T)))
    V=[(i,a^b,a,b) for i,A in enumerate(T) for a,b in combinations(A,2)]
    D=[d for i,d,a,b in V]
    r=len(basis(iter(D)))
    I,path=common([1<<i for i,d,a,b in V],D)
    log=[("rank",len(V),r,len(I),dict(Counter(path)))]
    J,A=([],I) if r==len(I) else split(len(T),V,I)
    start=[B[0] for B in T]
    for j in A:
        i,d,a,b=V[j]
        start[i]=a
    base=reduce(xor,start,0)
    # Solver keeps the first independent columns, beginning with A.
    # High bits give canonical quotient coordinates even with dependent D.
    coords=solver([V[j][1] for j in A]+D)[0]
    levels={0:()}
    for i in J:
        inc=[(coords(a^start[i]),a) for a in T[i]]
        levels={k^(v>>len(A)):x+(a,) for k,x in levels.items() for v,a in inc}
        if len(levels)>limit:
            return None,log+[("limit",len(J),r-len(A),len(levels))]
    log.append(("quotient",len(J),r-len(A),len(levels)))
    assert len(J)+len(A)==len(I)
    assert len(levels)<=1<<(r-len(A))

    def lift(y):
        z=coords(y^base)
        if z is None or z>>len(A) not in levels:
            return None
        out=start[:]
        for i,a in zip(J,levels[z>>len(A)]):
            out[i]=a
            z^=coords(a^start[i])
        assert z>>len(A)==0
        for k,j in enumerate(A):
            if (z>>k)&1:
                i,d,a,b=V[j]
                out[i]=b
        assert reduce(xor,out,0)==y and all(x in B for x,B in zip(out,M))
        return out
    return lift,log


def solve(M,y,*,limit=None):
    lift,log=prepare(M,limit=limit)
    if lift is None:
        return "outside",None,log
    x=lift(y)
    return ("verified" if x is not None else "empty"),x,log
