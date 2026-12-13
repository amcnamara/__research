"""Maximal binary families missing one value on each two-coordinate projection.

Internal words are little endian. Bit n-1 is the last (new) axis and the
excluded edge has all earlier bits zero. omitted_masks() converts to the
lexicographic convention of check_earlier_lifts_before_the_sixty_hall_corners.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb


def maximal(n, avoid=True):
    """Enumerate arbitrary subsets by membership, without a tree promise."""
    points = tuple(x for x in range(1<<n) if not avoid or x % (1<<(n-1)))
    indices = tuple(combinations(range(n),2))
    codes = {x:tuple(1<<((x>>i&1) + 2*(x>>j&1)) for i,j in indices) for x in points}

    def extend(chosen,seen,eligible):
        # Include smaller unused points when checking maximality.
        if not eligible:
            yield chosen
        for x in eligible:
            if chosen and x<=chosen[-1]:
                continue
            union = tuple(a|b for a,b in zip(seen,codes[x]))
            leave = tuple(y for y in eligible if y!=x and
                          not any(a|b==15 for a,b in zip(union,codes[y])))
            yield from extend(chosen+(x,),union,leave)
    yield from extend((),(0,)*len(indices),points)


def degrees(n,tree):
    reached = {tree[0]}
    deg = Counter()
    labels = set()
    for a,b in combinations(tree,2):
        if (a^b).bit_count()==1:
            assert a^b not in labels
            labels.add(a^b)
            deg[a]+=1
            deg[b]+=1
    for _ in range(n):
        reached |= {x for x in tree if any((x^y).bit_count()==1 for y in reached)}
    assert len(tree)==len(reached)==n+1 and len(labels)==n
    return deg


def residual(n,tree):
    if n<3:
        raise ValueError("the single remaining edge at n=2 is a separate case")
    d=degrees(n,tree)
    excluded=(0,1<<(n-1))
    if any(x in d and d[x]<3 for x in excluded):
        return None
    return tuple(x for x in tree if x not in excluded)


def expected(n):
    if n<3:
        raise ValueError("the tree formula uses at least three directions")
    # Label nonroot vertices by the unique direction to their parent.
    def two_children(m):
        return (m+1)**(m-1)-m**(m-1) if m>=2 else 0
    both = sum(comb(n-1,j)*two_children(j)*two_children(n-1-j) for j in range(n))
    one = 2*sum(comb(n-1,d-1)*n**(n-d-1)*(n-d) for d in range(3,n))
    neither = (2**n-2*n)*(n+1)**(n-2)
    return Counter({n+1:neither,n:one,n-1:both})


def omitted_masks():
    """Yield the whole omitted profile set, including the fixed edge.

    Bit i denotes tuple i in product((1,2), repeat=5), with 1 for zero.
    The edge therefore contributes the two low bits of each output mask.
    """
    def reverse(x):
        return sum((x>>j&1)<<(4-j) for j in range(5))
    for family in maximal(5):
        yield 3 | sum(1<<reverse(x) for x in family)


def verify(n):
    away=set(maximal(n))
    got=Counter(map(len,away))
    pred=Counter()
    count=0
    for tree in maximal(n,False):
        count+=1
        family=residual(n,tree)
        if family is not None:
            pred[family]+=1
    assert count==(1<<n)*(n+1)**(n-2)
    assert pred==Counter(away)
    assert all(got[t]==expected(n)[t] for t in range(1,n+2))
    # Select an absent pattern on each pair. If the set is maximal, no
    # additional point off the edge can avoid all selected patterns.
    if n==5:
        for f in away:
            selected=[]
            for i,j in combinations(range(5),2):
                axes=(1<<i)|(1<<j)
                missing={0,1<<i,1<<j,axes}-{x&axes for x in f}
                assert missing and (len(f)<6 or len(missing)==1)
                selected.append((axes,min(missing)))
            free=tuple(x for x in range(32) if x&15 and
                       all(x&axes!=s for axes,s in selected))
            assert free==f
    print(n,"all trees",count,"away from edge",sorted(got.items()))


if __name__=="__main__":
    # With just two directions a leaf may reattach only inside the omission.
    assert list(maximal(2))==[(1,3)]
    for k in range(3,6):
        verify(k)
    masks=sorted(omitted_masks())
    assert len(set(masks))==len(masks)==4886
    data=b"".join(x.to_bytes(4,"little") for x in masks)
    print("omitted including exceptional edge",Counter(map(int.bit_count,masks)),
          sha256(data).hexdigest())
