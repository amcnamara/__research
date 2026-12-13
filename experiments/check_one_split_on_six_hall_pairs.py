"""Independent cylinder compatibility and genuine nineteen-vertex tests."""
from collections import Counter
from itertools import combinations, permutations, product

FULL = (1<<64)-1
axes = range(6)
triples = tuple(sum(1<<i for i in q) for q in combinations(axes,3))
splits = tuple(t for t in triples if t&1)
parts = {t: tuple(v for v in range(64) if v & t==v) for t in triples}
cube = {(t,a):sum(1<<v for v in range(64) if v&t==a) for t in triples for a in parts[t]}


def connected(allowed):
    """Any supports of size >=2 on complementary triples must have one color.
    Then try every nonconstant coloring, leaving the supports unknown.
    """
    # Complete bipartite minus at most one edge is connected on every 2 x 2.
    for t in splits:
        u = 63^t
        assert sum(bool(cube[t,a]&cube[u,b]&allowed) for a in parts[t] for b in parts[u])>=63
    # For each two-element choice retain every opposing split with
    # at least two nonintersecting assignments on *each* of its halves.
    may = {}
    for t in triples:
        opts = set()
        for a,b in combinations(parts[t],2):
            points = (cube[t,a] | cube[t,b]) & allowed
            good = 0
            for i,q in enumerate(splits):
                if all(sum(not points&cube[s,c] for c in parts[s])>=2 for s in (q,63^q)):
                    good |= 1<<i
            opts.add(good)
        may[t] = opts
    counts = Counter()
    for red in range(1,1<<9):    # last split blue, no constant coloring
        fails = []
        for i,q in enumerate(splits):
            other = (1023^red) if red>>i&1 else red
            for t in (q,63^q):
                if all(other & ~allowed_split for allowed_split in may[t]):
                    fails.append(t)
        assert fails
        counts[len(fails)] += 1
    return counts


def omissions(d):
    missing = (1<<d)-1
    # First omitted word 0. Put bit zero in U. If d>1 put bit one in T.
    T = 14
    U = 63^T
    a,b = missing&T,missing&U
    if a:
        red = {(T,0),(U,b)}
        blue = {(T,a),(U,0)}
    else:
        red = {(T,0)}
        blue = {(T,2),(U,0),(U,b)}
    blue.update((t,c) for t in triples if t not in (T,U)
                for c in parts[t] if all(not cube[t,c]&cube[r] for r in red))
    sizes = Counter(t for t,_ in red|blue)
    assert len(sizes)==20 and min(sizes.values())>=2 and max(sizes.values())>2
    crossed = [cube[x]&cube[y] for x in red for y in blue if cube[x]&cube[y]]
    assert sorted(crossed)==[1,1<<missing]
    return len(red),len(blue)


def compatibilities():
    full = connected(FULL)
    assert sum(full.values())==511
    # Every non-complementary intersection, if present, contains >=2 points.
    assert all(not cube[x]&cube[y] or (cube[x]&cube[y]).bit_count()>=2
               for x,y in combinations(cube,2) if x[0]^y[0]!=63)
    assert connected(FULL^1)==full
    print("failed triples per cut",full,"after two lost tests",list(map(omissions,range(1,7))))


def one_split():
    """Hold one split fixed. Check the two pairs of maximal assignments
    and the eight direct completions that need a common price-four loss.
    """
    T,U = 7,56
    layers = {(j,v&j):sum(1<<k for k in range(64) if k&j==v&j)
              for j in range(64) if j.bit_count()==4 for v in range(64)}
    hit = 0
    for A,B in product(combinations(parts[T],2),combinations(parts[U],2)):
        assert all((cube[T,a]&cube[U,b]).bit_count()==1 for a,b in product(A,B))
        for r in axes:
            t,opts = (U,B) if T>>r&1 else (T,A)
            i = (opts[0]^opts[1]) & -(opts[0]^opts[1])
            assert i&t and not t>>r&1
            J = (63^t^(1<<r)) | i
            assert J.bit_count()==3 and not J>>r&1 and t&J==i
            for sign in (0,1):
                touched = set()
                for b in parts[J]:
                    profile = layers[J|(1<<r), b|(sign<<r)]
                    meets = [profile&cube[t,a] for a in opts if profile&cube[t,a]]
                    assert len(meets)==1 and meets[0].bit_count()==1
                    touched.update(meets)
                    hit += 1
                assert len(touched)==8
    print("one split, direct support extensions",hit)


def original():
    """Test the forced loss on the actual ordered host.
    Use just the earlier all-subgraph price table. Rebuild the permissions
    and names independently, including all possible outside omissions.
    """
    from check_closed_masks_for_six_ordered_hall_blocks import price

    def crosses(blocks):
        return [((1<<(3*(i//3)))-1) |
                ((blocks[i//3]>>(3*(i%3))&7)<<(3*(i//3))) for i in range(18)]

    def passes(rows,S):
        left = [i for i in S if i<18]
        right = sum(1<<(i-18) for i in S if i>=18)
        return len(S)==19 and all(rows[i]&right==right for i in left)

    def reports(r):
        inside = [3*r+i+d for d in (0,18) for i in range(3)]
        outside = tuple(range(3*r+3,18))+tuple(range(18,18+3*r))
        for size in (4,5,6):
            for marked in combinations(inside,size):
                for rest in combinations(outside,19-size):
                    yield size,set(marked)|set(rest)

    tally = Counter()
    for x,y in permutations(range(9),2):
        if x//3!=y//3 and x%3!=y%3:
            continue
        u,v = 511^(1<<x),511^(1<<y)
        assert price[u&v]==price[u]==price[v]==4
        for r in axes:
            masks = [508]*6
            masks[r] = u&v
            old = crosses(masks)
            pair = []
            for p in u,v:
                masks[r]=p
                here=crosses(masks)
                drops=[]
                for j in range(9):
                    q=p^(1<<j)
                    if q<p and price[q]==4:
                        masks[r]=q
                        drops.append(crosses(masks))
                pair.append((here,drops))
            for n,S in reports(r):
                if not passes(old,S):
                    continue
                assert all(passes(h,S) for h,_ in pair)
                losses = [sum(not passes(g,S) for g in D) for h,D in pair]
                assert sum(losses)>0
                tally[n, min(losses), max(losses)] += 1
    assert sum(tally.values())==36*6*(6+15)
    print("original nineteen-sets by local size and loss counts",tally)


if __name__=="__main__":
    compatibilities()
    one_split()
    original()
