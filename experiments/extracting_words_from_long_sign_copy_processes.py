"""Exact finite checks for compression of signed-coordinate maps and their schedules."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import prod


def apply(f, word):
    inputs = (*word, 1)
    return tuple((1 if v > 0 else -1)*inputs[abs(v)-1] for v in f)


def compose(first, second):
    # The word sees first and then second. A query pulls through second first.
    sources = (*first, len(first)+1)
    return tuple((1 if v > 0 else -1)*sources[abs(v)-1] for v in second)


def convolve(left, right):
    weights = defaultdict(Q)
    for first, p in left.items():
        for second, q in right.items():
            weights[compose(first, second)] += p*q
    return dict(weights)


@lru_cache(None)
def transition(f, k):
    n = len(f)
    masks = sorted(sum(1 << i for i in sites) for order in range(min(n,k)+1)
                   for sites in combinations(range(n), order))
    rank = {m: j for j, m in enumerate(masks)}
    result = []
    for m in masks:
        image = negative = 0
        for i, v in enumerate(f):
            if m & (1 << i):
                negative ^= (v < 0)
                if abs(v) <= n:
                    image ^= 1 << (abs(v)-1)
        result.extend((2*rank[image]+negative, 2*rank[image]+(1-negative)))
    return tuple(result)


def add_scaled(target, source, coefficient):
    for i, v in source.items():
        target[i] = target.get(i, 0) + coefficient*v
        if not target[i]:
            del target[i]


def affine_dependency(maps, k):
    # Each column encodes a whole deterministic query matrix. One row sums to
    # one for every map, so every linear dependence is affine automatically.
    pivots = {}
    for j, f in enumerate(maps):
        column = {(i, image): Q(1) for i, image in enumerate(transition(f, k))}
        relation = {j: Q(1)}
        while column:
            i = min(column)
            if i not in pivots:
                scale = column[i]
                pivots[i] = ({z: v/scale for z, v in column.items()},
                             {z: v/scale for z, v in relation.items()})
                break
            old, coefficients = pivots[i]
            scale = -column[i]
            add_scaled(column, old, scale)
            add_scaled(relation, coefficients, scale)
        else:
            assert sum(relation.values()) == 0
            return relation
    return None


def compress(dist, k, bits=None):
    kept = dict(dist)
    while True:
        maps = list(kept)
        relation = affine_dependency(maps, k)
        if relation is None:
            break
        step = min(kept[maps[i]]/v for i, v in relation.items() if v > 0)
        for i, v in relation.items():
            kept[maps[i]] -= step*v
            assert kept[maps[i]] >= 0
            if not kept[maps[i]]:
                del kept[maps[i]]
    if bits is not None:
        scale = 1 << bits
        rounded = {f: Q(int(p*scale), scale) for f, p in kept.items()}
        rounded[next(iter(kept))] += 1-sum(rounded.values())
        kept = {f: p for f, p in rounded.items() if p}
    assert set(kept) <= set(dist) and sum(kept.values()) == 1
    return kept


def matrix(dist, k):
    nrows = len(transition(next(iter(dist)), k))
    rows = [[Q(0)]*nrows for _ in range(nrows)]
    for f, p in dist.items():
        for i, j in enumerate(transition(f, k)):
            rows[i][j] += p
    return rows


def distance(a, b):
    return max(sum(abs(x-y) for x, y in zip(u, v)) for u, v in zip(a, b))


def mixture(terms):
    result = defaultdict(Q)
    for weight, dist in terms:
        for f, p in dist.items():
            result[f] += weight*p
    return dict(result)


def schedule_checks():
    maps = {f: Q(1, 36) for f in product((1, -1, 2, -2, 3, -3), repeat=2)}
    short = compress(maps, 1)
    assert len(short) < len(maps) and matrix(short, 1) == matrix(maps, 1)
    # One- and two-point signed queries need not retain the three-point law.
    signs = {tuple(v*(i+1) for i, v in enumerate(word)): Q(1, 8)
             for word in product((-1,1), repeat=3)}
    reduced = compress(signs, 2)
    assert len(reduced) < len(signs) and matrix(reduced, 2) == matrix(signs, 2)
    # Append independently sampled parents after compressing partial maps.
    partial = {(v, u, 4): Q(1, 9) for v, u in product((1, -2, 4), repeat=2)}
    def append(dist):
        return {(*f[:2], j): p/3 for f, p in dist.items() for j in (-1, 2, 4)}
    assert matrix(append(compress(partial, 1)), 1) == matrix(append(partial), 1)
    # Directly check chronological compositions including noncommuting choices.
    source = {(2,-1): Q(1,3), (-2,-2): Q(1,5), (3,2): Q(7,15)}
    other = {(-2,1): Q(2,7), (1,-3): Q(5,7)}
    assert matrix(convolve(source, other), 2) != matrix(convolve(other, source), 2)
    for f, g in product(source, other):
        for word in product((-1,1), repeat=2):
            assert apply(compose(f,g), word) == apply(g, apply(f, word))
        frow, grow = transition(f, 2), transition(g, 2)
        assert transition(compose(f,g), 2) == tuple(frow[j] for j in grow)
    exact = convolve(source, other)
    approx = compress(exact, 1, 15)
    initial = distance(matrix(exact, 1), matrix(approx, 1))
    allowed = initial
    for _ in range(4):
        exact = convolve(exact, exact)
        candidate = convolve(approx, approx)
        approx = compress(candidate, 1, 15)
        rounding_error = distance(matrix(candidate, 1), matrix(approx, 1))
        assert rounding_error <= Q(2*len(candidate), 1 << 15)
        allowed = 2*allowed + rounding_error
        assert distance(matrix(exact, 1), matrix(approx, 1)) <= allowed
        assert set(approx) <= set(exact)
    # Uniform horizon in {0,...,15} from independent binary segments.
    identity = {(1,2): Q(1)}
    step = compressed = identity
    direct, segment = defaultdict(Q), source
    for _ in range(16):
        for f, p in step.items():
            direct[f] += p/16
        step = convolve(step, source)
    for _ in range(4):
        choice = mixture(((Q(1,2), identity), (Q(1,2), segment)))
        compressed = compress(convolve(compressed, choice), 1)
        segment = compress(convolve(segment, segment), 1)
    assert matrix(compressed, 1) == matrix(direct, 1) and set(compressed) <= set(direct)
    return len(short), len(reduced)


def rare_pin_check():
    rare = Q(1, 1 << 60)
    # The generator overwrites all inputs on every step, so its first-step law
    # is stationary. The clean event is observed on the fourth site's sign.
    dist = {(5,5,-5,5): 16*rare/17, (5,5,5,5): rare/17,
            (5,5,5,-5): 1-rare}
    retained = compress(dist, 3, 70)
    word = (-1,)*4
    def read(law):
        mass = loss = Q(0)
        clean = []
        for f, prob in law.items():
            a, b, c, pin = apply(f, word)
            if pin > 0:
                mass += prob
                loss += prob*(a == b == c)
                if not a == b == c:
                    clean.append(f)
        return mass, loss, clean
    u, raw, _ = read(dist)
    v, result, clean = read(retained)
    assert u == rare and raw/u == Q(1,17) and abs(u-v) < u/10
    assert v > 0 and result/v < Q(1,8) and all(f in dist for f in clean) and clean
    assert distance(matrix(dist, 3), matrix(retained, 3)) < u/8
    assert read(compress(dist, 3, 10))[0] in (0, Q(1,1024))


def hitting_checks():
    for length in (4, 8, 20):
        n = length+1
        advance = tuple(min(i+2, n) for i in range(n))
        reset = (1,)*length+(n,)
        initial = (-1,)*length+(1,)
        counts = [1]+[0]*length
        histories = {tuple(range(1,n+1)): 1}
        for t in range(1, 41):
            nxt = [0]*n
            for i, count in enumerate(counts):
                nxt[min(length, i+1)] += count
                nxt[length if i == length else 0] += count
            counts = nxt
            assert Q(counts[-1], 2**t) <= Q(t, 2**length)
            if length == 4 and t <= 8:
                updated = defaultdict(int)
                for f, count in histories.items():
                    for g in (advance, reset):
                        updated[compose(f,g)] += count
                histories = updated
                assert sum(v for f,v in histories.items() if apply(f, initial)[0] == 1) == counts[-1]
        f = tuple(range(1,n+1))
        for _ in range(length):
            f = compose(f, advance)
        assert apply(f, initial) == (1,)*n
        for first in (-1,1):
            for aux in (-1,1):
                assert int(first == -1 == aux)+int(first == -1 == -aux) == (first != 1)


def crt_checks():
    primes = (11,13,17)
    period = prod(primes)
    def word(t):
        return tuple(1 if t % p < (p-1)//2 else -1 for p in primes)
    counts = defaultdict(int)
    for t in range(period):
        counts[word(t)] += 1
    for target in product((-1,1), repeat=3):
        residues = [0 if s == 1 else p-1 for p,s in zip(primes,target)]
        t = sum(r*(period//p)*pow(period//p, -1, p) for p,r in zip(primes, residues)) % period
        assert word(t) == target == word(t+(1 << 90)*period)
        assert counts[target] == prod((p-s)//2 for p,s in zip(primes,target))
        failures = sum(count for x,count in counts.items() if len({s*v for s,v in zip(target,x)}) == 1)
        expect = (1+sum(Q(target[i]*target[j], primes[i]*primes[j])
                        for i in range(3) for j in range(i+1,3)))/4
        assert Q(failures, period) == expect >= (1-Q(3,121))/4
    # Act on the actual disjoint permutation cycles, by 91 binary squarings.
    start, permutation, initial = 0, [], []
    for p in primes:
        permutation.extend(1+start+(i+1) % p for i in range(p))
        initial.extend(1 if i < (p-1)//2 else -1 for i in range(p))
        start += p
    duration = (1 << 90) + 71
    segment = tuple(permutation)
    accumulated = tuple(range(1, len(initial)+1))
    remaining = duration
    while remaining:
        if remaining & 1:
            accumulated = compose(accumulated, segment)
        remaining >>= 1
        segment = compose(segment, segment)
    final_word = apply(accumulated, initial)
    assert tuple(final_word[i] for i in (0, primes[0], sum(primes[:2]))) == word(duration)
    return period


if __name__ == '__main__':
    sizes = schedule_checks()
    rare_pin_check()
    hitting_checks()
    print(f'Actual-map exact supports 36→{sizes[0]} and 8→{sizes[1]}; noncommuting compositions, '
          f'four rounded doublings, 16 uniform-horizon choices, a 2^-60 clean pin, '
          f'120 hitting bounds, and all {crt_checks()} CRT times passed.')
