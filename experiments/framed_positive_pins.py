"""Direct labelled local-complementation reachability with distinguished pendant pairs."""

from collections import deque
from itertools import combinations
from random import Random

from prime_cancellation import graph_rows
from prime_moment_obstruction import violation


def complement_at(rows, u):
    neighbors = rows[u]
    return tuple(row ^ ((neighbors ^ (1 << i)) if neighbors & (1 << i) else 0)
                 for i,row in enumerate(rows))


def test_graph(base, matching=False):
    n=len(base)
    pins=7
    expected = any(not violation(base,x) for x in range(7,1 << n) if x & pins == pins)
    if matching:
        base = [r | (1 << n) if i < 3 else r for i,r in enumerate(base)] + [pins]
        n += 1
    # Number the terminals 0,1,2 and their pendant vertices n,n+1,n+2.
    initial=tuple(r ^ (1 << (i+n)) if i < 3 else r for i,r in enumerate(base))+(1,2,4)
    keep=pins | (7 << n)

    def target(rows):
        for i in range(3):
            if rows[n+i] & keep != (1 << i):
                return False
        core=[rows[i] & pins for i in range(3)]
        return not any(core) if matching else all(w.bit_count() % 2 == 0 for w in core)

    # Restricting after an LC at a kept vertex agrees with LC after restricting;
    # hence all nonterminal deletions may be postponed to the end of the sequence.
    seen={initial}
    queue=deque([initial])
    attainable=False
    while queue:
        rows=queue.popleft()
        if target(rows):
            attainable=True
            break
        for u in range(len(rows)):
            if rows[u].bit_count() < 2:
                continue
            after=complement_at(rows,u)
            if after not in seen:
                seen.add(after)
                queue.append(after)
    assert attainable == expected, (base,attainable,expected)
    return expected,len(seen)


def check_words():
    rng=Random(4793)
    count=0
    for n in range(2,9):
        for _ in range(20):
            rows=graph_rows(n,[e for e in combinations(range(n),2) if rng.randrange(2)])
            u=rng.randrange(n)
            after=complement_at(rows,u)
            for x in range(1 << n):
                parity=(rows[u] & x).bit_count() % 2
                xp=x ^ ((1 ^ parity) << u)
                assert bool(violation(rows,x)) == bool(violation(after,xp))
                count+=1
    return count


if __name__ == '__main__':
    rng=Random(3298)
    stats=[0,0,0]
    for n in (3,4,5):
        edges=list(combinations(range(n),2))
        masks=range(1 << len(edges)) if n<=4 else rng.sample(range(1 << len(edges)),32)
        for mask in masks:
            base=graph_rows(n,[e for j,e in enumerate(edges) if mask & (1 << j)])
            ok,states=test_graph(base)
            stats[int(ok)]+=1
            stats[2]+=states
    framed = [0,0,0]
    for n in (3,4,5):
        edges=list(combinations(range(n),2))
        masks=range(1 << len(edges)) if n<=4 else rng.sample(range(1 << len(edges)),16)
        for mask in masks:
            base=graph_rows(n,[e for j,e in enumerate(edges) if mask & (1 << j)])
            ok,states=test_graph(base,matching=True)
            framed[int(ok)]+=1
            framed[2]+=states
    print('single matching target (no, yes, states)',framed)
    print(check_words(),'affine word transfers; rooted decisions (no, yes, orbit states)',stats)
