"""Exact Gibbs sweeps on the literal successful tapes, with many private lifts."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import log2
from random import Random

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run, sliced
from one_affine_slice_per_guard_layer import entropy
from one_guard_readouts_by_binary_group_products import bits
from two_bases_that_lose_short_cubic_directions import pivots


def tree(b, bad):
    """Replace an initial subtree of leaves by one physical output off the graph."""
    m = (1 << b)-1
    g = [None]*m
    layer = [(0,1)]
    for _ in range(b):
        children = []
        for h,c in layer:
            m -= 1
            g[m] = h,c
            children.extend([(h ^ (1 << m), c), (1 << m, 0)])
        layer = children
    h = [0]*len(g)
    shift = 0
    for p, ((f,c),y) in enumerate(zip(layer,sorted(cubic(b)),strict=True)):
        if p < bad:
            y = 1 << b
        shift ^= c*y
        for j in bits(f):
            h[j] ^= y
    return g,h,shift


def sweep(keep, blocks):
    """Pair endpoints. The paths are unique since every block is replaced once."""
    n = len(keep)
    joint = {(z,z): Fraction(1,n) for z in keep}
    cost = 0
    for mask in blocks:
        rows = defaultdict(list)
        for z in keep:
            rows[z & ~mask].append(z)
        after = defaultdict(Fraction)
        for (z,t), prob in joint.items():
            opts = rows[t & ~mask]
            for v in opts:
                after[z,v] += prob/len(opts)
        for i in [0,1]:
            c = Counter()
            for pair, prob in after.items():
                c[pair[i]] += prob
            assert set(c) == set(keep) and set(c.values()) == {Fraction(1,n)}
        joint = after
        cost += sum(len(row)*log2(len(row)) for row in rows.values())/n
    info = sum(float(w)*log2(float(w)*n**2) for w in joint.values())
    assert abs(info-(log2(n)-cost)) < 1e-9
    return joint, info


def peel(cols, cutoff, cap):
    """Use small literal caps. Price each heavy event on the full tapes below."""
    open_ids = list(range(len(cols)))
    assignment = {0}
    sparse = []
    while True:
        active = [open_ids[j] for j in pivots([cols[k] for k in open_ids])]
        if len(active) <= cutoff:
            break
        sparse.append(sum(1 << j for j in active))
        values = {linear([cols[j] for j in active],x)
                  for x in range(1 << len(active)) if x.bit_count() < cap}
        assignment = {u ^ v for u in assignment for v in values}
        open_ids = [j for j in open_ids if j not in active]
    span = {0}
    for j in open_ids:
        span.update([v ^ cols[j] for v in span])
    assert len(span) <= 1 << cutoff
    moves = {x ^ y ^ z for x in assignment for y in assignment for z in span}
    assert len(moves) <= len(assignment)**2*len(span)
    return sparse, moves-{0}


def check(g, h, shift, b, width, cutoff, cap, accept=lambda z,x: True):
    m = len(g)
    graph = cubic(b)
    tapes = range(1 << m)
    word = [run(g,z)[0] for z in tapes]
    label = [linear(h,x)^shift for x in word]
    good = {z:label[z] for z in tapes if label[z] in graph and accept(z,word[z])}
    if not good:
        return
    n = len(good)
    total = len(tapes)
    cost = log2(total/n)
    blocks = [((1 << min(width,m-i))-1) << i for i in range(0,m,width)]
    joint, info = sweep(good,blocks)
    assert info <= (len(blocks)-1)*cost + 1e-9

    @lru_cache(None)
    def rule(j, prefix):
        # Prefix controls are frozen. All remaining physical flags are formal inputs.
        offset, cols = sliced(g,h,((1 << m)-1) ^ ((1 << j)-1),prefix)
        xs, dirs = peel(cols[:width],cutoff,cap)
        return offset,cols,xs,dirs

    def hot(j,z):
        base, cols, xs, _ = rule(j,z % (1 << j))
        assert (base ^ shift ^ linear(cols,word[z] >> j)) == label[z]
        return any((word[z] >> j & k).bit_count() >= cap for k in xs)

    def path(x,y):
        yield x
        for mask in blocks:
            x = x & ~mask | y & mask
            yield x

    paths = {(x,y) for x in good for y in good if all(t in good for t in path(x,y))}
    assert paths == joint.keys()
    heavy = sum(hot(j,z) for j in range(0,m,width) for z in tapes if label[z] in graph)
    cover, starts, visits = defaultdict(set), defaultdict(set), defaultdict(dict)
    failed = Fraction()
    miss_raw = 0
    for (x,y), prob in joint.items():
        seq = list(path(x,y))
        if any(hot(k*width,t) or hot(k*width,v) for k,(t,v) in enumerate(zip(seq,seq[1:]))):
            failed += prob
            continue
        starts[y].add(label[x])
        for k,(t,v) in enumerate(zip(seq,seq[1:])):
            j = k*width
            moves = rule(j,y % (1 << j))[3]
            delta = label[t]^label[v]
            if delta:
                assert delta in moves
                if width == 1 and delta != h[j]:
                    miss_raw += 1
            cover[y].update(moves)
            visits[y][label[t],k] = label[v]
    # Each adjacent edge touches two uniform-on-success marginals.
    assert failed <= Fraction(2*heavy,n)
    for y, support in starts.items():
        latest = {a:max(j for p,j in visits[y] if p == a)
                  for a,_ in visits[y] if a != label[y]}
        outgoing = set()
        for a,j in latest.items():
            v = visits[y][a,j]
            assert v == label[y] or latest[v] > j
            outgoing.add(a ^ v)
        assert len(outgoing) == len(latest) and outgoing <= cover[y]
        assert len(support) <= 1+len(cover[y])
    cnt = max((1+len(c) for c in cover.values()),default=1)
    err = entropy({i:v for i,v in enumerate((failed,1-failed)) if v})
    assert entropy(Counter(good.values())) <= log2(cnt)+info+err+b*float(failed)+1e-9
    return (n,n*n-len(paths),len(paths),round(info,9),round((len(blocks)-1)*cost,9),
            miss_raw,heavy,failed,cnt)


def main():
    for bad in (0,1,2):
        for width in (1,2,3):
            z = check(*tree(3,bad),3,width,width,1)
            assert z[0] == (8-bad)*16 and z[7] == 0
            print("bad leaves, width, sweep",bad,width,z)
            if bad == width == 1:
                assert z[1:3] == (1280,11264) and z[5] > 0
    # Parity alone spends the full correlation allowance, despite a constant label.
    g = [(0,1)]*8
    for width in (1,2,4):
        row = check(g,[0]*8,0,3,width,width,1,lambda z,x: x.bit_count()%2 == 0)
        assert row[3] == row[4] == 8/width-1
    print("even parity information",7,3,1)
    rng = Random(451173)
    counts = Counter()
    for i in range(64):
        g = [(rng.randrange(1 << (7-j)) << (j+1),rng.getrandbits(1)) for j in range(8)]
        h = [rng.randrange(8) for _ in g]
        result = check(g,h,rng.randrange(8),2,3,1,2,
                       lambda z,x: (z+x+i)%5 != 0)
        counts["empty" if not result else "mixed" if 0 < result[7] < 1 else
               "lost" if result[7] else "all"] += 1
    print("literal sparse tests",counts)
    assert counts["mixed"] > 0


if __name__ == "__main__":
    main()
