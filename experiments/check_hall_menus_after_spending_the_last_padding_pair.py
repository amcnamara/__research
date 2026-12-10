"""Independent menu, deletion-game, matching and literal-word checks at the rank switch."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from hall_cuts_after_the_two_deficit_rank_switch import rooted_cut
from hall_words_with_two_public_unmatched_pairs import two_deficit_cut


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def edge_bit(n, i, j):
    return 1 << (n*i+j)


def pre_root(n, charges):
    p = n-2
    mask = (1 << (n*n))-1
    for i,terminal in enumerate(charges):
        mask ^= edge_bit(n,i,i)
        if terminal is not None:
            mask ^= (edge_bit(n,p+terminal,i) if terminal < 2
                     else edge_bit(n,i,p+terminal-2))
    return mask


@cache
def reports(n):
    """Enumerate vertex subsets directly from the root permissions, including size n+2."""
    root = pre_root(n,(None,)*(n-2))
    out = []
    for size in (n+1,n+2):
        for subset in combinations(range(2*n),size):
            rows = [v for v in subset if v < n]
            cols = [v-n for v in subset if v >= n]
            need = sum(edge_bit(n,i,j) for i in rows for j in cols)
            if not need & ~root:
                out.append((sum(1 << v for v in subset),need,size))
    return tuple(out)


def feasible(n, mask, exact=True):
    return [(w,s) for w,s,j in reports(n) if not s & ~mask and (not exact or j == n+1)]


@cache
def game(n,mask):
    """A fresh positive child killing the actual reported word forces a new run."""
    best = None
    for word, support in feasible(n,mask):
        price = 1+max((game(n,mask^(1 << e)) for e in bits(support)),default=0)
        best = price if best is None else min(price,best)
    return 0 if best is None else best


def raw_switches():
    stats = Counter()
    for n in range(3,8):
        p = n-2
        for g in (0,1):
            for assigned in product(range(4),repeat=p-g):
                charges = assigned+(None,)*g
                y = pre_root(n,charges)
                prior = feasible(n,y)
                overfull = [w for w,s in feasible(n,y,False) if w.bit_count() > n+1]
                stats['oversized global controls'] += len(overfull)
                choices = []
                for r,c in product(range(2),repeat=2):
                    edge = edge_bit(n,p+r,p+c)
                    moved = y^edge
                    after = feasible(n,moved,False)
                    left, right = assigned.count(r),assigned.count(2+c)
                    assert len(after) == (1 << (left+g))+(1 << (right+g))
                    pairs = [(i,i) for i in range(p)]+[(p+r,p+c)]
                    free = sum(len({(w >> i)&1 for w,_ in after}) == 2 for i,j in pairs)
                    assert free == left+right+g+1
                    for w,_ in after:
                        assert w.bit_count() == n+1
                        assert all(((w >> i)^(w >> (n+j))) & 1 for i,j in pairs)
                    if n <= 4:
                        assert game(n,moved) == free+1
                        stats['exact post-switch games'] += 1
                    choices.append((edge,left+right))
                    stats['post-switch roots'] += 1
                    stats['post-switch reports'] += len(after)
                for w,support in prior:
                    if g and w & ((1 << (p-1)) | (1 << (n+p-1))):
                        # A final selected pair has an actually present edge to an old opposite.
                        l = p-1
                        candidates = [edge_bit(n,p+j,l) for j in range(2)]
                        candidates += [edge_bit(n,l,p+j) for j in range(2)]
                        hits = [bit for bit in candidates if bit & support]
                        assert hits and all(feasible(n,y^bit) for bit in hits)
                        stats['last-pair spends'] += len(hits)
                    else:
                        # For g=1 this includes all four old vertices in the current word.
                        hits = [int(bool(edge & support)) for edge,_ in choices]
                        assert sum(hits) >= 2+2*g
                        scores = [v+h for (_,v),h in zip(choices,hits,strict=True)]
                        assert n+max(scores) >= 3*n//2
                        stats['actual terminal reports'] += 1
    # If globally oversized outputs were allowed, one killed word could simply shrink.
    n = 3
    full = pre_root(n,(None,))
    large = sum(1 << i for i in (0,1,2,4,5))
    smaller = large ^ 1
    child = full ^ edge_bit(n,0,1)
    assert large in {w for w,_ in feasible(n,full,False)}
    assert large not in {w for w,_ in feasible(n,child,False)}
    assert smaller in {w for w,_ in feasible(n,child)} and not (smaller & ~large)
    return dict(stats)


def count_bound():
    # All terminal multisets up to side 22. At a switch with g=1 all four must be present.
    out = {}
    tallies = 0
    for n in range(3,23):
        p = n-2
        minimum = n
        for g in (0,1):
            j = p-g
            for a in range(j+1):
                for b in range(j-a+1):
                    for c in range(j-a-b+1):
                        d = j-a-b-c
                        for absent in (range(-1,4) if not g else (-1,)):
                            score = max(x+y+int(absent not in (r,k+2))
                                        for r,x in enumerate((a,b)) for k,y in enumerate((c,d)))
                            minimum = min(minimum,score)
                            tallies += 1
        assert n+minimum == 3*n//2
        out[n] = ((3*n//2-1).bit_length(),(2*n-2).bit_length())
    assert out[6] == (4,4) and out[7] == (4,4) and out[12] == (5,5) and out[22] == (6,6)
    return tallies, {n:out[n] for n in (6,7,12,22)}


@cache
def matchings(n):
    return tuple(tuple((sum(edge_bit(n,i,j) for i,j in zip(rows,cols,strict=True)),
                        sum(1 << i for i in rows))
                       for rows in combinations(range(n),s) for cols in permutations(range(n),s))
                 for s in range(n+1))


def reference(n,y):
    """Enumerate missing matchings and their actually exposed row names."""
    all_rows = (1 << n)-1
    for size in reversed(range(n+1)):
        available = [r for m,r in matchings(n)[size] if not m & y]
        if not available:
            continue
        if size == n:
            return 0, 0
        exposed = 0
        for rows in available:
            exposed |= all_rows ^ rows
        cols = all_rows
        for i in bits(exposed):
            cols &= y >> (n*i)
        kept = exposed
        for _ in range(n-size-1):
            kept &= kept-1
        return kept | (cols << n), n-size
    raise AssertionError('empty matching is always available')


def inputs(program, masks):
    return [sum(((y >> e)&1) << k for k,y in enumerate(masks)) for e in program.cells]


def named(program, masks):
    vals = program.circuit.evaluate(inputs(program,masks),(1 << len(masks))-1)
    for k in range(len(masks)):
        yield tuple(sum(((vals[rail[a]] >> k)&1) << i for i,rail in enumerate(program.vertices))
                    for a in (0,1)), (vals[program.decision] >> k)&1


def check_array(n, program):
    counts = Counter()
    for start in range(0,1 << len(program.cells),256):
        masks = [sum(1 << e for j,e in enumerate(program.cells) if x >> j & 1)
                 for x in range(start,min(start+256,1 << len(program.cells)))]
        for y,((selected,opposite),yes) in zip(masks,named(program,masks),strict=True):
            ref,d = reference(n,y)
            assert yes == bool(d)
            if d:
                assert (selected,opposite) == (ref,((1 << (2*n))-1)^ref)
            else:
                assert selected == opposite == 0
            counts[d] += 1
    return dict(counts)


def arrays():
    for n in (2,3,4):
        p = n-2
        pairs = tuple((i,i) for i in range(p))
        q = two_deficit_cut(n,pairs)
        print('independent graph ranks',n,len(q.circuit.ops),len(q.circuit.inversions),
              check_array(n,q),flush=True)
        if n == 4:
            renamed = two_deficit_cut(4,((3,1),(0,2)))
            print('off-diagonal installed matching',check_array(4,renamed),flush=True)
        if n >= 3:
            for charges in ([0]*p,[0]*(p-1)+[None],[1]*p):
                root = pre_root(n,charges) ^ edge_bit(n,p,p)
                small, free = rooted_cut(n,root,(*pairs,(p,p)))
                assert len(free) == charges.count(0)+charges.count(2)+charges.count(None)+1
                assert len(small.circuit.inversions) == len(free).bit_length()
                print('rooted program',n,charges,len(free),len(small.circuit.ops),
                      check_array(n,small),flush=True)
    # Two flexible pairs tied by a directed cycle contribute just one shared rail.
    pairs = ((0,0),(1,1),(2,2))
    root = (1 << 16)-1
    for i,j in (*pairs,(0,1),(1,0)):
        root ^= edge_bit(4,i,j)
    merged, components = rooted_cut(4,root,pairs)
    assert components == ((0,1),(2,)) and len(merged.circuit.inversions) == 2
    print('tied flexible pairs',components,check_array(4,merged),flush=True)


if __name__ == '__main__':
    print('raw menu checks',raw_switches(),flush=True)
    print('tally checks and gate bounds',count_bound(),flush=True)
    arrays()
