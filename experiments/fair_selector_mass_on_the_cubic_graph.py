"""Charge fair control tapes, physical lifts and paired directions separately."""
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from random import Random

from one_guard_readouts_by_binary_group_products import bits, truth
from sidon_interfaces import multiply, rank


def cubic(b):
    p = {2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131, 8: 283}[b]
    return {x | (multiply(x, multiply(x, x, b, p), b, p) << b) for x in range(1 << b)}


def linear(columns, w):
    out = 0
    for i in bits(w):
        out ^= columns[i]
    return out


def run(g, z):
    x = enabled = 0
    for i in reversed(range(len(g))):
        if truth(g[i], x):
            enabled |= 1 << i
            x |= z & (1 << i)
    return x, enabled


def successful(g, t, columns, s):
    for z in range(1 << len(g)):
        x, enabled = run(g, z)
        label = linear(columns, x)
        if label in s and all(truth(row, x) for row in t):
            yield z, (x, enabled, label)


def padding():
    s = cubic(3)
    for gate in (5, 7):
        # One affine test, 4 one-hot labels {0,1,2,3}, only 0 on graph.
        g = [(1 << gate, 0)]*5 + [(512, 1)]*2 + [(512, 0)]*2 + [(0, 1)]
        t = [(480, 0)]
        all_pass = dict(successful(g, t, [0]*5+[0, 1, 2, 3, 0], set(range(4))))
        physical = {x: lab for x, _, lab in all_pass.values()}
        fair = Counter(lab for _, _, lab in all_pass.values())
        assert len(physical) == 35 and fair == Counter({j: 128 for j in range(4)})
        assert sum(lab in s for lab in physical.values()) == (32 if gate == 5 else 1)
        print("pad", gate, Counter(physical.values()), "tape", fair)
    for b in (3, 5, 8):
        q = 1 << b
        full = dict(successful([(0, 1)]*(2*b), [], [1 << j for j in range(2*b)], cubic(b)))
        assert len(full) == len({lab for _, _, lab in full.values()}) == q
        heavy = dict(successful([(q, 0)]*b+[(0, 1)], [], [1 << j for j in range(b)]+[0], cubic(b)))
        assert Counter(v[2] for v in heavy.values()) == Counter({0: q+1})
        print("free", len(full), q*q, "sole valid", len(heavy), 2*q)


def sliced(g, columns, mask, outside):
    # The effective decoder treats the physical flags on 'mask' as inputs.
    def expose(local):
        x = local
        for i in reversed(range(len(g))):
            if outside >> i & 1 and truth(g[i], x):
                x |= 1 << i
        return linear(columns, x)
    c = expose(0)
    return c, [expose(1 << j) ^ c for j in bits(mask)]


def charge(g, tests, columns, s, groups, r):
    m = len(g)
    assert sum(groups) == (1 << m)-1 and sum(gp.bit_count() for gp in groups) == m
    good = dict(successful(g, tests, columns, s))
    remaining = set(good)
    by_label = defaultdict(set)
    for x, _, label in good.values():
        by_label[label].add(x)
    mx = max(map(len, by_label.values()), default=0)
    stats = []
    for mask in groups:
        width = mask.bit_count()
        pieces = defaultdict(list)
        for z in good:
            pieces[z & ~mask].append(z)
        deleted = set()
        max_lifts = max_list = max_kernel = 0
        for outside, piece in pieces.items():
            c, frame = sliced(g, columns, mask, outside)
            max_kernel = max(max_kernel, width-rank(frame))
            lift = defaultdict(set)
            for z in piece:
                x, _, label = good[z]
                local = sum((x >> j & 1) << i for i, j in enumerate(bits(mask)))
                assert c ^ linear(frame, local) == label
                lift[label].add(x & mask)
            exceptional = {c ^ linear(frame, w) for w in range(1 << width)
                           if w.bit_count() < r} & s
            diffs = {linear(frame, w) for w in range(1 << width) if w.bit_count() <= 2*r}
            for a, b in combinations(s, 2):
                if a ^ b in diffs:
                    exceptional.update((a, b))
            bound = max(map(len, lift.values()))
            max_lifts = max(max_lifts, bound)
            classes = defaultdict(list)
            seen = set()
            for z in piece:
                x, enabled, label = good[z]
                if label in exceptional:
                    seen.add(label)
                    continue
                deleted.add(z)
                cut = list(bits(enabled & mask))[r-1]
                classes[cut, (z & mask) >> (cut+1)].append(z)
            for (cut, suffix_tape), block in classes.items():
                assert len({(good[z][0] & mask) >> (cut+1) for z in block}) == 1
                assert len({good[z][2] for z in block}) == 1
                free = (mask & ((1 << (cut+1))-1)).bit_count()
                assert len(block) << r <= bound << free
            max_list = max(max_list, len(seen))
        assert len(deleted) << r <= width*max_lifts << m
        remaining -= deleted
        stats.append((len(deleted), max_lifts, max_list, max_kernel))
    atoms = Counter(v[2] for v in good.values())
    d = len(groups)
    # Check the projection inequality on actual retained sites per successful label.
    kept = Counter(good[z][2] for z in remaining)
    sets = [Counter(y for _, y in {(z & ~mask, good[z][2]) for z in remaining})
            for mask in groups]
    for lab, size in kept.items():
        assert size**(d-1) <= prod(tab[lab] for tab in sets)
    assert len(remaining)**d <= (max(atoms.values(), default=0)
                                 * prod(a[2] for a in stats) << (m*(d-1)))
    return (len(good), len(atoms), mx, len(remaining), stats)


def interleaved():
    # Each time is a group of three flags. Guards can cross group boundaries.
    # Fix two lanes. The third maps to the decoder by an invertible triangular map.
    d, b = 3, 3
    m = 2*b*d
    g = [(0, 1) if j % d == 0 or j >= m-d else
         ((1 << (j+d-1)) | (1 << (j+d)), j % 2) for j in range(m)]
    columns = [1 << (j//d) for j in range(m)]
    groups = [sum(1 << j for j in range(h, m, d)) for h in range(d)]
    answer = charge(g, [(7, 0)], columns, cubic(b), groups, 1)
    print("interleaved", answer)
    assert answer[2] > 100 and all(row[1] == 1 and not row[3] for row in answer[-1])


def random():
    rng = Random(1974)
    retained = cuts = examples = 0
    for m in range(7, 12):
        for i in range(30):
            g = [(rng.randrange(1 << (m-j-1)) << (j+1), rng.randrange(2)) for j in range(m)]
            d = 1 + i % 3
            groups = [sum(1 << j for j in range(k, m, d)) for k in range(d)]
            tests = [(rng.randrange(1 << m), rng.randrange(2)) for _ in range(i % 4)]
            columns = [rng.randrange(256) for _ in g]
            size, labels, mx, keep, stats = charge(g, tests, columns, cubic(4), groups, 1+(i//3)%2)
            retained += keep
            cuts += sum(x[0] for x in stats)
            examples += bool(size)
    print("nonempty tests, retained, tape deletions across groups", examples, retained, cuts)
    assert cuts and retained


if __name__ == "__main__":
    padding()
    random()
    interleaved()
