"""Independent finite checks for the proper triangle-sum cycle/cocycle construction."""

from itertools import combinations, product
from random import Random


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length()-1
        x ^= low


def total(words, mask):
    answer = 0
    for i in bits(mask):
        answer ^= words[i]
    return answer


def space(generators):
    words = [0]
    for gen in generators:
        words += [w ^ gen for w in words]
    return words


def basis(words, first=()):
    span = {0}
    generators = []
    for w in (*first, *words):
        if w not in span:
            generators.append(w)
            span.update([z ^ w for z in span])
    return generators


def graphic(edges):
    return [(1 << i) ^ (1 << j) for i,j in edges]


def cycles(cols):
    """Enumerate kernel words independently of any ground-set decomposition."""
    pivots = {}
    generators = []
    for i,col in enumerate(cols):
        support = 1 << i
        while col:
            top = col.bit_length()-1
            if top not in pivots:
                pivots[top] = col,support
                break
            row,w = pivots[top]
            col ^= row
            support ^= w
        if not col:
            generators.append(support)
    return space(generators)


def dual(cols):
    b = basis(cycles(cols))
    return [sum(((row >> i)&1) << j for j,row in enumerate(b)) for i in range(len(cols))]


def pairspace(cols):
    cs = cycles(cols)
    ds = cycles(dual(cols))
    assert len(cs)*len(ds) == 1 << len(cols)
    assert all((c & d).bit_count()%2 == 0 for c in cs for d in ds)
    return cs,ds


def std(cols):
    """Send the distinguished triangle to columns 1,2,3, extending a basis."""
    gens = basis(cols, cols[:2])
    coordinate = {v:i for i,v in enumerate(space(gens))}
    result = [coordinate[v] for v in cols]
    assert result[:3] == [1,2,3]
    return result, len(gens)


def rawsum(a,b):
    """Direct represented 3-sum via a common rank-two subspace."""
    left, r = std(a)
    right, _ = std(b)
    return left[3:] + [((x >> 2) << r) | (x & 3) for x in right[3:]]


def mode(c,d):
    return min(c & 7,(c & 7)^7), d & 7


def spokes(c):
    return (int(bool(c&1)^bool(c&4)) |
            (int(bool(c&1)^bool(c&2)) << 1) |
            (int(bool(c&2)^bool(c&4)) << 2))


def trace(t):
    return (int(bool(t&1)^bool(t&2)) |
            (int(bool(t&2)^bool(t&4)) << 1) |
            (int(bool(t&4)^bool(t&1)) << 2))


MODES = {(c,d) for c,d in product(range(4),range(8))
         if d.bit_count()%2 == 0 and (c&d).bit_count()%2 == 0}

TRI = [(0,1),(1,2),(2,0)]
STAR = [(0,3),(1,3),(2,3)]
K4 = graphic(TRI+STAR)
# Contract element 6 joining vertices 3 and 4 and delete the parallel copy 7.
WHEEL = graphic(TRI+[(0,3),(1,4),(2,3),(3,4),(0,4)])
# Vertex 0 is the wheel hub. The triangle survives unchanged.


def lift_map(minor_space, child_space, forbidden, cycle):
    """Choose linear sections with zero on deletions or contractions respectively."""
    gens = basis(minor_space, [7] if cycle else [])
    lifts = [7 if cycle and w==7 else next(y for y in child_space
             if (y & 63) == w and (y & forbidden) == 0) for w in gens]
    assert all(w in child_space for w in lifts)
    return dict(zip(space(gens),space(lifts)))


def child_info(cols, clab, dlab):
    cs,ds = pairspace(cols)
    mc,md = pairspace(K4)
    liftc = lift_map(mc,cs,1<<7,True)
    liftd = lift_map(md,ds,1<<6,False)
    exterior = ~7
    table = {m:set() for m in MODES}
    for c,d in product(cs,ds):
        if (c & d & exterior) == 0:
            table[mode(c,d)].add(total(clab,c&exterior)^total(dlab,d&exterior))
    assert all(table.values())

    # Pull labels back separately, independently determine their three spoke weights.
    def fc(c):
        return total(clab,liftc[c] & exterior)
    def fd(d):
        return total(dlab,liftd[d] & exterior)
    cw = [0] + [fc(next(c for c in mc if c>>3 == h)) for h in (3,5)]
    dw = [fd(next(d for d in md if d>>3 == h)) for h in (1,2,4)]
    assert all(fc(c) == total(cw,c>>3) for c in mc)
    assert all(fd(d) == total(dw,d>>3) for d in md)
    for c,d in product(mc,md):
        if (c & d & exterior) == 0:
            assert (liftc[c] & liftd[d] & exterior) == 0
            assert (fc(c)^fd(d)) in table[mode(c,d)]

    canonical = {}
    for c,d in MODES:
        t = next(t for t in (0,1,2,4) if trace(t) == d)
        h = spokes(c)
        assert not (h&t)
        canonical[c,d] = total(cw,h)^total(dw,t)
        assert canonical[c,d] in table[c,d]
    # Every canonical c contribution uses a linear weight on its triangle.
    clin = [total(cw,spokes(1<<i)) for i in range(3)]
    assert total(clin,7) == 0
    dlocal = {d:canonical[0,d] for d in (0,3,5,6)}
    return table,canonical,clin,dlocal


def mod4weights(f,k):
    assert f[0] == 0
    weights = [[0]*3 for _ in range(k)]
    for i in range(k):
        a,b,c = ((f[d]>>i)&1 for d in (3,5,6))
        weights[i] = [a+b-c, a+c-b, b+c-a]
    return weights


def check_raw(a,b, rng):
    cs,ds = pairspace(a)
    ct,dt = pairspace(b)
    rc,rd = pairspace(rawsum(a,b))
    ns = len(a)-3
    def glue(x,y):
        return (x>>3) | ((y>>3)<<ns)
    assert set(rc) == {glue(x,y) for x in cs for y in ct if mode(x,0)==mode(y,0)}
    assert set(rd) == {glue(x,y) for x in ds for y in dt if (x&7)==(y&7)}
    direct = {(c,d) for c,d in product(rc,rd) if not (c&d)}
    def partition(cc,dd):
        result = {m:set() for m in MODES}
        for c,d in product(cc,dd):
            if not (c&d&~7):
                result[mode(c,d)].add((c,d))
        return result
    left,right = partition(cs,ds),partition(ct,dt)
    glued = {(glue(c,a), glue(d,b)) for m in MODES
             for c,d in left[m] for a,b in right[m]}
    assert direct == glued and all(left.values()) and all(right.values())
    # Compare an independently measured, 3-bit-labelled child table to the raw whole.
    k = 3
    lc,ld = ([rng.randrange(1<<k) for _ in a] for _ in range(2))
    wc,wd = ([rng.randrange(1<<k) for _ in b] for _ in range(2))
    tab,canon,lin,f = child_info(b,wc,wd)
    weights = mod4weights(f,k)
    represented = set()
    for m,words in left.items():
        c,d = m
        assert all((sum(w[i] for i in bits(d)) % 4) == 2*((f[d]>>j)&1)
                   for j,w in enumerate(weights))
        assert total(lin,c)^f[d] == canon[m]
        for x,y in words:
            local = total(lc,x&~7)^total(ld,y&~7)
            represented.update(local^z for z in tab[m])
    gc,gd = lc[3:]+wc[3:],ld[3:]+wd[3:]
    assert represented == {total(gc,c)^total(gd,d) for c,d in direct}
    return len(direct)


def multisum(k, rng):
    # Four disjoint triangular faces partition the twelve edges of the octahedron.
    triangles = [[(a,b),(b,c),(c,a)] for a,b,c in
                 [(0,2,4),(0,3,5),(1,2,5),(1,3,4)]]
    cols = graphic([e for tri in triangles for e in tri])
    spaces = pairspace(cols)
    tables = []
    for _ in range(4):
        wc,wd = ([rng.randrange(1<<k) for _ in WHEEL] for _ in range(2))
        tables.append(child_info(WHEEL,wc,wd)[:2])
    strong = valid = 0
    for c,d in product(*spaces):
        # No ordinary edges remain after all four interfaces. Overlap in virtual
        # triangles is allowed if the two boundary words are orthogonal on each.
        ms = [mode(c>>(3*i),d>>(3*i)) for i in range(4)]
        if not all(m in MODES for m in ms):
            continue
        valid += 1
        costs = {0:0}
        for (tab,canon),m in zip(tables,ms):
            new = {}
            for z,h in costs.items():
                for value in tab[m]:
                    y = z^value
                    new[y] = min(new.get(y,5),h+(value!=canon[m]))
            costs = new
        assert max(costs.values()) <= k
        strong += sum(v == k for v in costs.values())
    return valid,strong


def cographic_rank(edges, k, rng):
    # A non-star 3-cut plus three disjoint vertex-star cuts in the K3,3 side.
    cuts = [(0,1,2)] + [tuple(i for i,e in enumerate(edges) if v in e) for v in (3,4,5)]
    virtual = {i for cut in cuts for i in cut}
    assert len(virtual) == 12
    words = cycles(graphic(edges))
    minimal = sharp = 0
    for _ in range(8):
        labels = [[0 if i in virtual else 2*rng.randrange(2) for i in range(len(edges))]
                  for _ in range(k)]
        for cut in cuts:
            f = {0:0, **{d:rng.randrange(1<<k) for d in (3,5,6)}}
            ws = mod4weights(f,k)
            for i,row in enumerate(ws):
                for j,edge in enumerate(cut):
                    labels[i][edge] = row[j]
        costs = {x:tuple(sum(w[j] for j in bits(x)) % 4 for w in labels) for x in words}
        assert all(all(v%2 == 0 for v in z) for z in costs.values())
        for x in words:
            sub = [y for y in words if (y & x) == y]
            if any(y!=x and costs[y] == costs[x] for y in sub):
                continue
            rank = len(sub).bit_length()-1
            assert 1<<rank == len(sub) and rank <= k
            minimal += 1
            sharp += rank == k
    return minimal, sharp


def main():
    rng = Random(794202)
    assert len(MODES) == 10
    complete = TRI+[e for e in combinations(range(5),2)
                    if set(e) not in [set(x) for x in TRI]]
    # Two independently chosen cographic parents. The second distinguished cut
    # separates a triangle from a K3,3, with three distinct vertices on each side.
    bip = [(i,j) for i in range(3) for j in range(3,6)]
    nonstar = [(0,6),(1,7),(2,8)] + bip + [(6,7),(7,8),(8,6)]
    parents = [graphic(complete),dual(graphic(bip)),dual(graphic(nonstar))]
    counts = [check_raw(parent,WHEEL,rng) for parent in parents]
    print('raw disjoint cycle/cocycle pairs, graphic, dual K3,3 and nonstar dual:', *counts)
    degree_rng = Random(2065)
    for k in (1,2):
        print('mod-four bits, inclusion-minimal cycle supports, rank k:',
              k, *cographic_rank(nonstar,k,degree_rng))
    for k in (1,2,3):
        runs = [multisum(k,rng) for _ in range(6)]
        print('four-child bits, boundary configurations, outputs needing all k corrections:',
              k, sum(row[0] for row in runs), sum(row[1] for row in runs))


if __name__ == '__main__':
    main()
