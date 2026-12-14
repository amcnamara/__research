"""Two copies of each column. First freeze selector bits, then physical flags."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from random import Random

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run, sliced
from one_guard_readouts_by_binary_group_products import bits, truth
from sidon_interfaces import rank


def pack(mask, word):
    return sum((word >> j & 1) << i for i, j in enumerate(bits(mask)))


def words(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def first(columns):
    seen = set()
    mask = 0
    for i, c in enumerate(columns):
        if c not in seen:
            mask |= 1 << i
            seen.add(c)
    assert set(Counter(columns).values()) == {2} and rank(seen) == len(seen)
    return mask


def histogram(g, c, mask):
    return Counter(rank(sliced(g, c, mask, z)[1]) for z in words(((1 << len(g))-1) ^ mask))


def twins():
    for b in (2, 3, 4):
        n = 2*b
        g = [(1 << (j+1), 0) if j % 2 == 0 else (0, 1) for j in range(2*n)]
        c = [1 << (j//2) for j in range(2*n)]
        a = first(c)
        assert histogram(g, c, a) == Counter({n: 1 << n})
        rr = histogram(g, c, a << 1)
        assert rr == Counter({j: comb(n, j) for j in range(n+1)})
        mass = Counter(linear(c, run(g, tape)[0]) for tape in range(1 << (2*n)))
        assert all(mass[y] == 3**(n-y.bit_count()) for y in range(1 << n))
        graph = cubic(b)
        print("width, successful tapes, largest atom, denominator, later ranks",
              b, sum(mass[y] for y in graph), max(mass[y] for y in graph), 1 << (2*n), rr)
        # Fixing the physical first bit to one forces the second to one here.
        # Conditional probability 1 versus unconditioned 1/2 on that residual tape.
        if b == 2:
            for side in product((0, 1), repeat=n):
                mask = sum(1 << (2*i+j) for i, j in enumerate(side))
                for row in (mask, ((1 << (2*n))-1) ^ mask):
                    assert min(histogram(g, c, row)) == (row & a).bit_count()
            assert (1 << n) == 16


def labels(s, c, columns, r):
    # All low-weight offsets and both ends of each short nonzero difference.
    width = len(columns)
    small = {c ^ linear(columns, w) for w in range(1 << width) if w.bit_count() < r}
    short = {linear(columns, w) for w in range(1 << width) if w.bit_count() <= 2*r}
    answer = small & s
    for x, y in combinations(s, 2):
        if x ^ y in short:
            answer.update((x, y))
    return answer


def check(g, c, tests, b, r, t, u):
    n, m = 2*b, len(g)
    s = cubic(b)
    a = first(c)
    h = ((1 << m)-1) ^ a
    # Arbitrary interleavings, unequal endpoint ranks after outside controls.
    phase = {}
    for z in words(h):
        offset, table = sliced(g, c, a, z)
        assert rank(table) == n
        for j, v in zip(bits(a), table):
            # In the basis of first columns the adjustment uses earlier pivots.
            earlier = [c[i] for i in bits(a) if i < j]
            assert rank(earlier+[v ^ c[j]]) == len(earlier)
        phase[z] = offset, table, labels(s, offset, table, r)
    # Second stage: inject physically fixed values, never independent fresh
    # controls at the first positions. Keep the original denominator.
    second = {}
    for w in words(a):
        if w.bit_count() < t:
            offset = linear(c, w)
            frame = [c[i] for i in bits(h)]
            second[w] = labels(s, offset, frame, u)
    losses, atoms, timeline = Counter(), Counter(), defaultdict(set)
    for z in range(1 << m):
        x, enabled = run(g, z)
        y = linear(c, x)
        prefix = x & a
        offset, table, stage1 = phase[z & h]
        assert y == offset ^ linear(table, pack(a, prefix))
        if y not in s or any(not truth(q, x) for q in tests):
            continue
        atoms[y] += 1
        if y not in stage1:
            losses['list'] += 1
        elif (enabled & a).bit_count() >= t:
            losses['active'] += 1
        else:
            assert prefix in second
            residual = prefix
            for j in reversed(list(bits(h))):
                if (z >> j & 1) and truth(g[j], residual):
                    residual |= 1 << j
            assert x == residual
            timeline[z & h].add(prefix)
            if y not in second[prefix]:
                losses['second'] += 1
            else:
                losses['kept'] += 1
    L = max(len(v[2]) for v in phase.values())
    assert losses['list'] << r <= n << m
    assert losses['active'] << t <= L << m
    assert losses['second'] << u <= n*len(second) << m
    assert losses['kept'] <= max(atoms.values(), default=0)*len(set.union(*second.values()))
    assert max(map(len, timeline.values()), default=0) <= L
    return losses


def matchings(names):
    if not names:
        yield ()
    else:
        for j in names[1:]:
            for tail in matchings(tuple(t for t in names[1:] if t != j)):
                yield ((names[0], j),) + tail


def crossing():
    rng = Random(18142)
    total = Counter()
    cases = 0
    for b in (2, 3):
        n = 2*b
        m = 2*n
        for pairs in matchings(tuple(range(m))):
            if b == 3 and cases == 121:
                break
            basis = [1 << j for j in range(n)]
            for _ in range(2*n):
                i, j = rng.sample(range(n), 2)
                basis[i] ^= basis[j]
            c = [0]*m
            for q, (i, j) in enumerate(pairs):
                c[i] = c[j] = basis[q]
            g = [(rng.randrange(1 << (m-1-i)) << (i+1), rng.randrange(2)) for i in range(m)]
            tests = [(rng.randrange(1 << m), rng.randrange(2)) for _ in range(cases % 3)]
            total.update(check(g, c, tests, b, 1, 2+cases%4, 1))
            cases += 1
    print("interleavings and charge partition", cases, total)
    assert cases == 121 and len(total) == 4


if __name__ == "__main__":
    twins()
    crossing()
