"""Recover indicated Boolean cores from the single-flip data and bounded balls."""
from itertools import combinations


def rank_two(table, n, i):
    left = tuple(table>>w&1 for w in range(1<<n) if not w>>i&1)
    right = tuple(table>>(w|1<<i)&1 for w in range(1<<n) if not w>>i&1)
    return any(left) and any(right) and left!=right


def candidate(table, n, word, sites):
    axes=sum(1<<i for i in sites)
    outside=sum(1<<i for i in range(n) if not (axes>>i&1) and not table>>(word^1<<i)&1)
    return sum(1<<w for w in range(1<<n) if not ((w^word)&outside)
               and table>>((word&~axes)|(w&axes))&1)


def test():
    cases=0
    for n in range(1,4):
        for T in range(1,1<<(1<<n)):
            for w in range(1<<n):
                if not T>>w&1:continue
                k=sum(rank_two(T,n,i) for i in range(n))
                base=candidate(T,n,w,())
                if k<=2:
                    assert (T==base)==all(((T^base)>>v&1)==0 for v in range(1<<n)
                                            if (v^w).bit_count()<=2)
                for cap in (1,2):
                    candidates=[candidate(T,n,w,sites) for h in range(min(n,cap)+1)
                                for sites in combinations(range(n),h)]
                    assert (T in candidates)==(k<=cap)
                    if k<=cap:
                        ball=sum(1<<v for v in range(1<<n) if (v^w).bit_count()<=2*cap)
                        assert all(Z==T for Z in candidates if not (Z^T)&ball)
                cases+=1
    return cases


if __name__=="__main__":
    print("All nonempty tables and published words through three sites:",test())
