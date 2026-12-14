"""Arbitrary independent blocks against a fixed noisy cubic test.

A shape may have several block choices with the same projected input.
All redraw probabilities and image collisions below are rational.
Only the reported entropy and information comparisons use floats.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import fsum, log2, prod
from operator import xor

from testing_hamming_errors_in_the_second_cubic_coordinate_on_a_tree import powers, walsh
from sidon_interfaces import rank


def entropy(freq):
    n = sum(freq.values())
    return fsum(float(c/n)*log2(n/c) for c in freq.values() if c)


def corners(b):
    cube = powers(b)
    def B(x, y):
        return (cube[x] ^ cube[y] ^ cube[x ^ y]) & 1
    sub = [1 << i for i in range(b)]
    options = []
    while sub:
        pair = next(((a, c) for a in sub for c in sub if B(a, c)), None)
        if pair is None:
            break
        a, c = pair
        options.append((0, a, c))
        sub = [x ^ B(x, c)*a ^ B(x, a)*c for x in sub if x != a and x != c]
    options += [(0, x) for x in sub]
    assert rank([v for part in options for v in part]) == b
    assert all(B(x, y) == 0 for i, w in enumerate(options) for v in options[:i]
               for x in w for y in v)
    blocks = [[(x ^ (cube[x] << b), 1) for x in part] for part in options]
    return blocks


def masses(blocks, b):
    mask = (1 << b)-1
    cube = powers(b)
    records = {}
    for word in product(*(range(len(part)) for part in blocks)):
        value, weight = zip(*(block[j] for j, block in zip(word, blocks)))
        xz = reduce(xor, value)
        x = xz & mask
        records[word] = (x, cube[x] ^ (xz >> b), prod(weight))
    return records


def prefix_law(blocks, b, k):
    return counter_by_sum([[(x % (1 << b), v) for x, v in part] for part in blocks[:k]])


def counter_by_sum(blocks):
    dist = Counter({0: 1})
    for part in blocks:
        out = Counter()
        for x, n in dist.items():
            for y, m in part:
                out[x ^ y] += n*m
        dist = out
    return dist


def atom_bound(blocks, b, k, dist, outcomes, cost):
    """The block version of the large-atom implication."""
    mass = sum(dist.values())
    peak = F(max(dist.values()), mass)
    cap = 1
    while peak*(1 << (cap-1)) < 1:
        cap += 1
    diff = Counter()
    for part in blocks[:k]:
        n = sum(w for _, w in part)
        for (x, w), (y, v) in product(part, repeat=2):
            diff[(x ^ y) % (1 << b)] += F(w*v, n*n)
    low = [a for a in range(1 << b)
           if sum(w for x, w in diff.items() if (x & a).bit_count() % 2) <= cap]
    assert len(low)*2 >= peak*(1 << b)
    packed = {x for x in diff if sum((a & x).bit_count() % 2 for a in low)*4 <= len(low)}
    dim = rank(packed)
    assert dim <= 6*cap and sum(v for x, v in diff.items() if x not in packed) <= 4*cap
    refs, expected = [], F(0)
    for part in blocks[:k]:
        n = sum(w for _, w in part)
        prob, ref = min((F(sum(w for x, w in part if (x ^ h) % (1 << b) not in packed), n), h)
                        for h, _ in part)
        refs.append(ref)
        expected += prob
    assert expected <= 4*cap
    hist, rare = Counter(), 0
    for word, w in outcomes.items():
        u = [part[j][0] for part, j in zip(blocks[:k], word)]
        rare += w*sum((x ^ r) % (1 << b) not in packed for x, r in zip(u, refs))
        hist[reduce(xor, u, 0) % (1 << b)] += w
    assert rare <= cost+2*expected+1e-8
    ell = (len(blocks)*max(map(len, blocks))).bit_length()
    assert entropy(hist) <= dim+ell*(1+rare)+1e-8


def split(blocks, b, records, kept, k):
    """Resample at one given prefix length, testing all retained double draws."""
    mask = (1 << b)-1
    p = sum(kept.values())
    cost = log2(1/p)
    laws = Counter()
    suffix = defaultdict(list)
    mean = F(0)
    for word, f in kept.items():
        x, error, _ = records[word]
        y = reduce(xor, (blocks[i][word[i]][0] for i in range(k)), 0)
        suffix[word[k:]].append((word[:k], y, x, error, f/p))
        mean += error.bit_count()*f/p
        laws[x] += f/p
    dist = prefix_law(blocks, b, k)
    atom_bound(blocks, b, k, dist, {w: f/p for w, f in kept.items()}, cost)
    peak = F(max(dist.values()), sum(dist.values()))
    joint, pairs, rest, err, left = Counter(), Counter(), Counter(), Counter(), Counter()
    reconstruct = defaultdict(set)
    residual = Counter()
    mismatch = F(0)
    for tail, opts in suffix.items():
        s = sum(x[-1] for x in opts)
        for x1, z1, u1, e1, mass1 in opts:
            for x2, z2, u2, e2, mass2 in opts:
                w = mass1*mass2/s
                both = x1, x2
                joint[both, tail] += w
                pairs[both] += w
                rest[tail] += w
                left[z1 & mask] += w
                delta = e1 ^ e2
                err[delta] += w
                mismatch += w*delta.bit_count()
                # Must compare the projected input, even if two choices differ.
                if z1 & mask == z2 & mask:
                    residual[x1+tail] += w*p
                else:
                    reconstruct[both, delta].add(u1)
                    assert (u1 ^ u2) == (z1 ^ z2) & mask
    assert all(len(c) <= 2 for c in reconstruct.values())
    coll = sum(residual.values())/p
    assert sum(joint.values()) == 1 and p*coll <= peak
    assert mismatch*b <= 2*mean*(b-mean)
    leak = entropy(pairs)+entropy(rest)-entropy(joint)
    assert leak <= 2*cost+1e-8
    assert all(w <= kept[key] for key, w in residual.items())
    if residual:
        r = Counter()
        for key, w in residual.items():
            r[records[key][0]] += w
        extra = min(1+float(coll)*entropy(r), float(coll)*b)
    else:
        extra = 0
    assert entropy(laws) <= entropy(left)+leak+entropy(err)+1+extra+1e-8
    return residual, (len(joint), coll, mean/b, mismatch/b, leak)


def walk(blocks, b, records, kept, denominator):
    probs = []
    for _ in range(8):
        p = sum(kept.values())
        if not p:
            break
        threshold = p/denominator
        for k in range(1, len(blocks)+1):
            d = prefix_law(blocks, b, k)
            if max(d.values()) <= threshold*sum(d.values()):
                residual, data = split(blocks, b, records, kept, k)
                assert denominator*sum(residual.values()) <= p
                probs.append((k, p, data[1]))
                kept = residual
                break
        else:
            break
    return probs

def run():
    signs = [tuple(walsh([int((x ^ a) in (0, 1, 2)) for x in range(4)])[1:])
             for a in range(4)]
    assert all(prod(v) == -1 for v in signs)
    print("three translated characters /3", signs)
    cases = draws = 0
    for b in (4, 6, 8):
        blocks = corners(b)
        rec = masses(blocks, b)
        assert all(not z & 1 for _, z, _ in rec.values())
        assert len(rec) == len({x for x, z, n in rec.values()})
        p = {w: F(n, len(rec)) for w, (x, z, n) in rec.items() if z.bit_count() <= b//3}
        print("corners", b, "all/pass", len(rec), len(p), "order", [len(j) for j in blocks])
        for k in range(len(blocks)+1):
            left, data = split(blocks, b, rec, p, k)
            cases += 1
            draws += data[0]
            if k == 2:
                print("  redraw", data[:4], "leak", round(data[4], 7))
        print("  auto", walk(blocks, b, rec, p, b))
    # Other independent blocks have nonuniform atoms, duplicate input
    # directions within a block and a further randomized filter.
    b = 5
    cube = powers(b)
    blocks = [[(0, 4+i), (x ^ cube[x] << b, 2), (x ^ (cube[x] ^ 1) << b, 1)]
              for i, x in enumerate([2, 7, 6, 10, 24])]
    ref = prod(sum(v for _, v in block) for block in blocks)
    rec = masses(blocks, b)
    p = {w: F(n*(1+(x & 1)), 2*ref) for w, (x, z, n) in rec.items() if z.bit_count() <= 2}
    for k in range(len(blocks)+1):
        left, data = split(blocks, b, rec, p, k)
        cases += 1
        draws += data[0]
        if k == 2:
            diff = sum(weight for key, weight in left.items())
            print("unequal, duplicate", data[:4], "leak", round(data[4], 7),
                  "residual", diff)
    # Fixed zero and the one-hot words are all retained and exact.
    b = 8
    blocks = [[(0, 1), ((1 << i) ^ powers(b)[1 << i] << b, 1)] for i in range(b)]
    rec = masses(blocks, b)
    p = {w: F(1, 256) for w in rec if sum(w) <= 1}
    assert all(rec[key][1] == 0 for key in p)
    trial = walk(blocks, b, rec, p, 2)
    print("exact retries", trial)
    assert len(trial) >= 2 and trial[0][0] < trial[1][0]
    print("all splits and double draws", cases, draws)


if __name__ == "__main__":
    run()
