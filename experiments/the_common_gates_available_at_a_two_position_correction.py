"""Check the pair bank against the signed table classification.

Use the producer only as a test harness. The chooser never gets this
provenance, and the spectral upper bound does not require parsing it.
"""
from collections import Counter
from itertools import combinations_with_replacement as triu
from itertools import combinations
from testing_a_double_hit_on_the_two_signed_public_words import (
    fixture,rename,relabel,satisfied,Random,
)
from second_differences_with_just_two_physical_positions import (
    profiles,edge,vertex_count,
)


def types(F):
    """Every wire in the Gram and direction stage, in actual creation order."""
    table={}
    V=tuple(v[0] for v in F.V)
    W=tuple(w[0] for w in F.W)
    for j,(v,w) in enumerate(zip(V,W,strict=True)):
        assert F.ops[w][0]=='xor' and F.ops[w][1][0]==v
        table[v]='first',(j,j),None
        table[w]='last',(j,j),None
    last=max(W)
    for t in range(last+1,F.core+1):
        op,args=F.ops[t]
        if op=='copy':
            # All explicit aliases in the core copy a previous bit.
            assert args[0]<t and args[0] not in F.tags.values()
            if args[0] in table:
                table[t]=table[args[0]]
            elif -args[0] in table:
                table[-t]=table[-args[0]]
            continue
        x,y=args
        if x in V and y in V and op=='and':
            table[t]='first',(V.index(x),V.index(y)),None
        elif x in W and y in W and op=='and':
            table[t]='last',(W.index(x),W.index(y)),None
        else:
            u,B,C=table[x]
            if u=='both':
                assert op=='and' and table[abs(y)]==('xor',B,C)
                table[t]='equal' if y<0 else 'different',B,C
            else:
                v,E,D=table[y]
                assert C is None and D is None
                if op=='xor' and v=='last':
                    assert u=='first' and B==E
                    table[t]='delta',B,None
                elif op=='xor':
                    assert u==v=='first' and B!=E
                    table[t]='xor',B,E
                else:
                    assert op=='and' and u==v=='delta' and B!=E
                    table[t]='both',B,E
    assert all(table[F.delta[B]]==('delta',B,None) for B in F.delta)
    return table


def value(tup,x,y):
    mode,B,C=tup
    def val(T,z):
        return (z>>T[0]&1)*(z>>T[1]&1)
    a=val(B,x)
    b=val(B,y)
    if isinstance(mode,int):
        return mode>>(a+2*b)&1
    if C is None:
        return {'first':a,'last':b,'delta':a^b}[mode]
    c=val(C,x)
    d=val(C,y)
    flip=(a!=b) and (c!=d)
    return int({'xor':a!=c,'both':flip,'different':flip and a!=c,
                'equal':flip and a==c}[mode])


def check():
    F=fixture(2812,12,True)
    n,H=F.full()
    p,C=rename(n,H,Random(3787))
    words=[relabel(w,p) for w in F.pair(12)]
    assert satisfied(C,*words)
    types_by_name=types(F)
    counts=Counter(t[0] for t in types_by_name.values())
    d=F.m
    assert len(F.tags)==len(list(triu(range(d),2)))
    flips=0
    for x in range(16):
        first,last,_=F.direct(F.raw(x))
        X,Y=(sum(b<<i for i,b in enumerate(z)) for z in (first,last))
        labels=F.pair(x)
        actual=relabel(labels[0],p).to_bytes((n+7)//8,'little')
        for name,tup in types_by_name.items():
            j=abs(p[abs(name)])-1
            v=((actual[j//8]>>(j%8))&1)^(p[abs(name)]<0)^(name<0)
            assert value(tup,X,Y)==v
            flips+=1
    print('common',len(types_by_name),sorted(counts.items()),flips)
    reads=0
    for profile in profiles():
        A,B,C,mode=profile
        q=vertex_count(*profile)
        for i,j in combinations(range(1<<q),2):
            if (i^j).bit_count()>2:
                continue
            for x,y in [(i,j),(j,i)]:
                z=value((mode,B,C),x,y)
                left=z*(x>>A[0]&x>>A[1]&1)
                right=z*(y>>A[0]&y>>A[1]&1)
                assert 1-2*(left^right)==edge(profile,x,y)
                reads+=1
    print('ordered table checks',reads)


if __name__=='__main__':
    check()
