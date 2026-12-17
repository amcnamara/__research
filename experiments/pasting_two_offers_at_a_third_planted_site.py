"""One-block public likelihoods, conditioned table directions and head crossings.

Every challenge in the first check is a row on the actual old names.
All probability masses and paste checks use integers or fractions.
The information comparison alone uses floating point logarithms.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import log2
from random import Random

from crossing_a_unique_triple_in_a_full_scan_of_the_signed_print import (
    bit, make_block, source)


def words():
    # Four straddlers among eight triples. All other entries are public.
    slots = (0, 1, 3, 6)
    w = []
    for i in slots:
        pairs = [(0, 0)]*8
        pairs[i] = (1, 1)
        _, n, x = source(2, [pairs])
        w.append(x)
    images = {0: 0}
    for j in range(n):
        label = sum((1 << k)*bit(v & (1 << j)) for k, v in enumerate(w))
        images.update({t ^ label: p ^ (1 << j) for t, p in images.items()})
    assert len(images) == 16
    assert all(bit(p & w[i]) == t >> i & 1 for t, p in images.items() for i in range(4))
    return w, images


def cube(x):
    return [i for i in range(x+1) if (i & x) == i]


def point(i, outside, d, v):
    assert (v & ~outside) == 0
    return i | (v & d), i | (v & ~d)


def masses(j):
    full = (1 << j)-1
    for r in range(j):
        i = 1 << r
        for d in cube(full ^ i):
            for v in cube(full ^ i):
                x, y = point(i, full ^ i, d, v)
                yield i, d, x, y


def entropy(counter):
    t = sum(counter.values())
    return -sum(a*log2(a/t)/t for a in counter.values() if a)


def h(joint, *index):
    cells = Counter()
    for v, weight in joint.items():
        cells[tuple(v[i] for i in index)] += weight
    return entropy(cells)


def fees(joint):
    # The first two coordinates are the two local inputs. The last
    # one holds either the old transcript or both refined bin labels.
    return (2*h(joint, 0,1)+h(joint, 0,2)+h(joint, 1,2)
            -2*h(joint, 0,1,2)-h(joint, 0)-h(joint, 1))


def tilt(j, mask, cap):
    # A legal alternating 2-bit transcript. The true kernel is
    # multiplied by one dyadic weight at each local endpoint.
    size = 1 << j
    def trace(x, y):
        a = bit(x & mask)
        b = bit((mask ^ (5 << a)) & y)
        return 2*a+b

    def raw(x, y):
        t = trace(x,y)
        return bit(t ^ x) + x.bit_count()-1, bit(t ^ y)+y.bit_count()-2
    draws = list(masses(j))
    z = sum(Q(2)**sum(raw(x,y)) for _, _, x, y in draws) / len(draws)
    c = z.numerator.bit_length()-z.denominator.bit_length()
    if Q(2)**c > z:
        c -= 1
    assert Q(2)**c <= z < Q(2)**(c+1)
    # Put the entire normalizer into the left weight before flooring.
    u = int(z != Q(2)**c) + c

    def refined(x, y):
        a, b = raw(x,y)
        return trace(x,y), a-u, b

    def kernel(x, y):
        t, a, b = refined(x,y)
        return (t,a,b), Q(2)**sum(raw(x,y))/z if abs(a+b) <= cap else Q(0)
    for x, y in product(range(size), repeat=2):
        assert kernel(x,y)[1] <= 2**(cap+2)
    joint, before = Counter(), Counter()
    for i, d, x, y in draws:
        t, a = kernel(x,y)
        joint[x,y,t] += a
        before[x,y,t[0]] += Q(2)**sum(raw(x,y))/z
    keep = sum(joint.values())/len(draws)
    assert 0 < keep <= 1
    assert fees(joint) <= (fees(before)+2)/float(keep)+2*log2(2*cap+1)
    tensor = {t for x in range(size) for y in range(size)
              for t, a in [kernel(x,y)] if a}

    # Verify rectangle factorization without dividing on a zero.
    for t in tensor:
        values = {(x,y): (a if v == t else 0)
                  for x, y in product(range(size), repeat=2)
                  for v, a in [kernel(x,y)]}
        (r, s), mx = max(values.items(), key=lambda pair: pair[1])
        assert all(values[x,s]*values[r,y] == mx*a for (x,y), a in values.items())

    # Direct full KL deficiency of the private bits given plant and directions.
    by_context = defaultdict(Counter)
    for i, d, x, y in draws:
        t, a = kernel(x, y)
        by_context[i,d,t][x,y] += a
    norm = sum(joint.values())
    full = part = 0
    sets = list(combinations(range(j), 3))
    for (i,d,t), cells in by_context.items():
        p = float(sum(cells.values()) / norm)
        full += p*(j-1-entropy(cells))
        for group in sets:
            field = sum(1 << k for k in group)
            if i & field:
                proj = Counter()
                for (a,b), v in cells.items():
                    proj[(a | b) & field] += v
                part += p*(2-entropy(proj))/(j-1)
    assert part <= 2*full/(j-1)+1e-10
    assert full <= fees(joint)+2*(cap+2-log2(keep))+1e-10

    # Keep the exterior direction fixed. Paste inside each triple.
    total = 0
    for group in sets:
        H = [1 << k for k in group]
        out, = [1 << k for k in range(j) if k not in group]
        for d in [0,out]:
            table = defaultdict(Counter)
            for x, y in product(cube(sum(H)),repeat=2):
                for v in [0,out]:
                    r, s = point(0,out,d,v)
                    t, a = kernel(x | r,y | s)
                    table[t][x,y] += a/2
            for t, m in table.items():
                scores = [m[i,i] for i in H]
                err = max(abs(m[x,y]-m[i,i]) for x,y in product(cube(sum(H)), repeat=2)
                          for i in H if x & y == i)
                bot, mid, top = sorted(scores)
                assert top <= m[sum(H),sum(H)]+2*err
                assert mid <= bot+3*err
                signs = [1-2*bit(mask & i) for i in H]
                assert abs(sum(a*b for a,b in zip(scores,signs))) <= (
                    bot*abs(sum(signs))+m[sum(H),sum(H)]+9*err)
                total += 1
    return float(keep), fees(joint), full, part, total


def controls():
    # On the promise these N rectangles name the exact plant.
    # At the all-ones input their sum is N. On the promise alone
    # one cannot charge their sum to one.
    j = 4
    draws = list(masses(j))
    joint = Counter()
    for i, d, x, y in draws:
        assert (x & y) == i
        joint[x,y,i] += 1
    assert set(x & y for _,_,x,y in draws) == {1,2,4,8}
    both = (1 << j)-1
    assert sum(((both & both) >> i) & 1 for i in range(j)) == 4
    # A separate unrefined product stays <=1 on every promised pair.
    ratio = lambda x,y: Q(8)**(x.bit_count()+y.bit_count()-j-1)
    assert max(ratio(x,y) for _,_,x,y in draws) == 1
    assert ratio(both,both) == 512
    print("certificate internal bits, mass at all ones, off-promise tilt",
          round(fees(joint),9), j, ratio(both,both))
    # Exhaust all 0-1 local factors at three sites, including empty input.
    passed = 0
    legal = [(x,y) for x,y in product(range(8),repeat=2) if (x & y).bit_count() == 1]
    for a,b in product(range(256),repeat=2):
        f = lambda x,y: (a >> x) & (b >> y) & 1
        w = [f(i,i) for i in [1,2,4]]
        d = max(abs(f(x,y)-f(x & y,x & y)) for x,y in legal)
        if not d:
            assert sum(w) in [0,1,3] and max(w) <= f(7,7)
            passed += 1
    print("Boolean rectangular pairs, zero variation",65536,passed)


def head():
    # Compare the crossing count at EVERY possible cut with two
    # local dictionaries. Variable-length movements and early stops.
    rng = Random(817)
    tests, paths = 0, set()
    q = 2
    for _ in range(24):
        rows, _, word = source(q, [make_block(q,rng) for _ in range(2)])
        rng.shuffle(rows)
        L = len(rows)
        # On half the paths oscillate through a variable initial
        # interval before continuing from the current signed clause.
        b = L//4 + rows[0][0] % (L//7)
        a = L//4 - 3
        order = [0] + [a,b]*300 if rng.randrange(2) else [0]
        for _ in range(80):
            key, bad = rows[order[-1]]
            if (key+bad+len(order)) % 97 == 3:
                break
            order.append((order[-1] + ((key ^ bad)%L) - L//2) % L)
        assert all(word & key != bad for key, bad in rows)
        dist = sum(abs(i-j) for i,j in zip(order,order[1:]))
        cuts = range(L//4, (3*L)//4)
        cost = Counter(c for a,b in zip(order,order[1:])
                       for c in range(min(a,b)+1,max(a,b)+1))
        paths.add(next(c for c in cuts if cost[c] <= 4*dist//L))
        for j in cuts:
            left, right = Counter(), Counter()
            switches = 0
            for a,b in zip(order,order[1:]):
                if (a < j) != (b < j):
                    switches += 1
                for c in range(min(a,b)+1,max(a,b)+1):
                    if c != j:
                        (left if c < j else right)[c] += 1
            assert switches == cost[j]
            assert all(left[c]+right[c] == cost[c] for c in cuts if c != j)
            tests += 1
    assert len(paths) > 1
    print("two-interval checks and distinct first light cuts",tests,len(paths))


if __name__ == "__main__":
    w, images = words()
    runs = [tilt(len(w),t,c) for t in images for c in [1, 2, 3]]
    print("rows, truncation tests, pasted contexts", len(images), len(runs),
          sum(row[-1] for row in runs))
    print("min retained, max internal, full and projected deficiencies",
          *(round(v,9) for v in (min(r[0] for r in runs),
            *(max(r[i] for r in runs) for i in [1,2,3]))))
    controls()
    head()
