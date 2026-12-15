"""Keep the original label budget at total rank loss at most one over F2.

Each input item is a nonzero binary vector plus a set of labels.
Components and the two-coordinate lift are polynomial. Only the final
two-part test enumerates the span of one small component.
"""
from collections import Counter
from itertools import combinations, product

from checking_recovered_parts_by_enumerating_their_total_loss import (
    costs, labels, rank, ring, truth,
)


def coordinates(vectors):
    pivots = {}
    reps = []
    for j,x in enumerate(vectors):
        v = 0
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x, v ^ (1 << j)
                v = 1 << j
                break
            a,y = pivots[k]
            x ^= a
            v ^= y
        reps.append(v)
    return reps


def bits(word):
    while word:
        b = word & -word
        yield b
        word ^= b


def factors(vectors):
    """A zero after quotienting remains as a singleton item."""
    graph = [set() for _ in vectors]
    for j,v in enumerate(coordinates(vectors)):
        for b in bits(v):
            i = b.bit_length()-1
            graph[i].add(j)
            graph[j].add(i)
    groups = []
    unseen = set(range(len(vectors)))
    while unseen:
        group = [unseen.pop()]
        for i in group:
            for j in graph[i]:
                if j in unseen:
                    unseen.remove(j)
                    group.append(j)
        groups.append(tuple(sorted(group)))
    return groups


def union(L,C):
    return frozenset().union(*(L[i] for i in C))


def pair_lift(vectors,L,d):
    # Work in basis coordinates. An appended row is zero on that basis.
    reps = coordinates(vectors)
    basis = [1<<j for j,v in enumerate(reps) if v==1<<j]
    for u,v in combinations(basis,2):
        tag = [int(bool(x&u) and bool(x&v)) for x in reps]
        if any(tag):
            blocks = factors([2*x+a for x,a in zip(reps,tag)])
            if all(len(union(L,C))<=d for C in blocks):
                return blocks
    return None


def two_parts(vectors,L,d):
    if len(union(L,range(len(L))))>2*d:
        return None
    reps = coordinates(vectors)
    basis = [1<<j for j,v in enumerate(reps) if v==1<<j]
    for i in range(1,1<<len(basis)):
        z = sum(v for j,v in enumerate(basis) if (i>>j)&1)
        high = z & -z
        blocks = factors([x^z if x&high else x for x in reps])
        ways = {(frozenset(),frozenset()):((),())}
        for C in blocks:
            row = union(L,C)
            nxt = {}
            for (a,b),(A,B) in ways.items():
                if len(a|row)<=d:
                    nxt[a|row,b] = A+C,B
                if len(b|row)<=d:
                    nxt[a,b|row] = A,B+C
            ways = nxt
            if not ways:
                break
        if ways:
            return list(next(iter(ways.values())))
    return None


def recover(vectors,L,d):
    if len(vectors)!=len(L) or not all(vectors) or d<0:
        raise ValueError("need nonzero vectors with one label set per item")
    if any(len(row)>d for row in L):
        return None
    blocks = factors(vectors)
    large = [C for C in blocks if len(union(L,C))>d]
    if not large:
        return blocks,"direct"
    if len(large)>1:
        return None
    C, = large
    U = [vectors[i] for i in C]
    R = [L[i] for i in C]
    for action in pair_lift,two_parts:
        result = action(U,R,d)
        if result:
            parts = [B for B in blocks if B!=C]+[tuple(C[j] for j in B) for B in result]
            return parts,action.__name__
    return None


def fan(k):
    return [(1,1,2,4,0)]+[(1,1,x,8<<j,0) for x in (2,4) for j in range(k)]


def test(gates,n,d):
    vals = [truth(n,g) for g in gates]
    rows = [labels(g) for g in gates]
    hist = costs(gates,vals,d)
    ans = recover(vals,rows,d)
    if ans is None:
        assert min(hist)>1
        print("reject",n,d,sorted(hist.items()))
        return "reject"
    groups,method = ans
    assert sorted(i for C in groups for i in C)==list(range(len(rows)))
    sizes = [len(union(rows,C)) for C in groups]
    price = sum(rank(vals[i] for i in C) for C in groups)-rank(vals)
    assert max(sizes)<=d and price==min(hist)<=1
    print(method,n,d,sorted(hist.items()),"sizes",sizes,"loss",price)
    return method


def switch():
    counts = Counter()
    for signs in product(range(4),repeat=5):
        gates = [(i,w&1,u,v,w>>1) for (i,_,u,v,_),w in zip(fan(2),signs)]
        vals = [truth(5,g) for g in gates]
        rows = [labels(g) for g in gates]
        t = min(costs(gates,vals,3))
        got = recover(vals,rows,3)
        assert (t<=1)==(got is not None)
        if got:
            groups,name = got
            assert sorted(i for C in groups for i in C)==list(range(len(rows)))
            assert max(len(union(rows,C)) for C in groups)<=3
            assert sum(rank(vals[i] for i in C) for C in groups)-rank(vals)==t
        counts[rank(vals),t,got[1] if got else "reject"] += 1
    print("same quadratic labels",sum(counts.values()),sorted(counts.items()))


if __name__ == "__main__":
    for extra in False,True:
        assert test(ring(extra),11+int(extra),3)=="pair_lift"
    assert test(fan(2),5,4)=="direct"
    assert test(fan(4),7,4)=="two_parts"
    assert test(fan(5),8,4)=="reject"
    switch()
