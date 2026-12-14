"""Check every triple of translated nonempty menus in a three-dimensional space."""
from collections import Counter
from functools import lru_cache,reduce
from itertools import combinations,combinations_with_replacement,product
from operator import xor
from unittest.mock import patch

import matching_nonrooted_menus_by_their_graphic_differences as graphic
from nonrooted_choices_on_faces_and_cubic_graphs import tetrahedron


def normalize(X):
    return min(tuple(sorted(v^a for v in X)) for a in X)


def direct(M):
    out={0}
    for X in M:
        out={a^x for a in out for x in X}
    return out


def periods(M):
    # Grow all simultaneous translations in the ambient space, never dropping a bit.
    K={0}
    while True:
        old=set(K)
        for X in M:
            S={a^p for a in X for p in old}
            K.update(z for z in range(8) if {a^z for a in S}==S)
        K=direct([K]*3)
        if K==old:
            break
    D={min(a^b^p for p in K) for X in M for a,b in combinations(X,2)}-{0}
    return len(K),len(D)


def compare():
    reps=sorted({normalize(T) for k in range(1,9)
                 for T in combinations(range(8),k)})
    counts=Counter()
    acquire=graphic.realize
    @lru_cache(None)
    def once(D):
        return acquire(D,True)
    with patch.object(graphic,"realize",lambda D,force:once(tuple(sorted(D)))):
        for i,B in enumerate(combinations_with_replacement(reps,3)):
            M=[{v^((i>>(3*j))&7) for v in X} for j,X in enumerate(B)]
            size,edges=periods(M)
            got=direct(M)
            for y in range(8):
                status,out,log=graphic.select(M,y)
                assert 1<<log[0][1]==size
                # A proper restriction of the seven nonzero columns embeds in K4.
                assert (status=="outside")==(edges==7)
                if status!="outside":
                    assert (out is not None)==(y in got)
                    if out is not None:
                        assert all(v in X for X,v in zip(M,out))
                        assert reduce(xor,out)==y
                counts[status]+=1
    print("three bits",len(reps),once.cache_info(),counts)


def boundary():
    M,_=tetrahedron()
    counts=Counter(reduce(xor,z) for z in product(*M))
    assert counts[0]==12 and counts[15]==9
    for y in range(16):
        status,z,log=graphic.select(M,y,True)
        assert status==("verified" if counts[y] else "empty")
        if y in (0,15):
            print("translated",y,z,log)
    chain=[{0,1},{0,1,2},{0,2,4},{0,3,4},{0,1,4}]
    assert graphic.realize(set(range(1,8)),True) is None
    assert all(not graphic.moving([X]) for X in chain[1:])
    for t in [1,2,4,8]:
        B=[{a<<(3*i) for a in X} for i in range(t) for X in chain]
        B+=[{a<<(3*t) for a in X} for X in M]
        y=(1<<(3*t+4))-1
        status,z,log=graphic.select(B,y,True)
        assert status=="verified" and reduce(xor,z)==y
        assert log[:2]==[("periods",3*t),("active",4)]
        print("Fano restrictions before quotient",t,len(B),log)


if __name__=="__main__":
    boundary()
    compare()
