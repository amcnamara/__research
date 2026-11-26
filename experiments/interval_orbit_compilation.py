"""Check terminal restriction of interval isometries and the strided SAT comb."""
from itertools import product
from math import lcm, prod
from random import Random


def image(pair, x):
    a, c, length, sign = pair
    return c + (x - a if sign == 1 else length - 1 - (x - a))


def normalize(pair):
    a, c, length, sign = pair
    if a > c:
        a, c = c, a
    if not length or (a == c and sign == 1):
        return None
    if sign == -1 and c < a + length:
        right = c + length
        length = (right - a) // 2
        c = right - length
    return (a, c, length, sign) if length else None


def prefix(pairs, size, keep):
    for right in range(size - 1, keep - 1, -1):
        pairs = [q for p in pairs if (q := normalize(p)) is not None]
        touching = [i for i, (_, c, length, _) in enumerate(pairs)
                    if c + length - 1 == right]
        if not touching:
            continue
        gi = min(touching, key=lambda i: pairs[i][1])
        a, c, length, sign = g = pairs[gi]
        inverse = (c, a, length, sign)
        for hi in touching:
            if hi == gi:
                continue
            h = pairs[hi]
            start, _, width, direction = h
            endpoints = [image(inverse, image(h, x)) for x in (start, start + width - 1)]
            pairs[hi] = (start, min(endpoints), width, sign * direction)
        pairs[gi] = (a + int(sign < 0), c, length - 1, sign)
    return [q for p in pairs if (q := normalize(p)) is not None]


def labels(size, edges):
    roots = list(range(size))
    def root(x):
        while roots[x] != x:
            x, roots[x] = roots[x], roots[roots[x]]
        return x
    for a, b in edges:
        roots[root(a)] = root(b)
    return [root(x) for x in range(size)]


def edges(pairs):
    return [(x, image(p, x)) for p in pairs for x in range(p[0], p[0] + p[2])]


def canonical(word):
    ordered = {}
    return [ordered.setdefault(x, len(ordered)) for x in word]


def reflect(pairs, length):
    return [(length - a - w, length - c - w, w, sign) for a, c, w, sign in pairs]


def restriction_tests(rng):
    count = 0
    for size in range(2, 18):
        for _ in range(45):
            pairs = []
            for _ in range(rng.randrange(12)):
                width = rng.randrange(1, size + 1)
                pairs.append((rng.randrange(size - width + 1), rng.randrange(size - width + 1),
                              width, rng.choice((-1, 1))))
            left, right = sorted(rng.sample(range(size + 1), 2))
            original = labels(size, edges(pairs))
            cut = prefix(pairs, size, right)
            cut = prefix(reflect(cut, right), right, right - left)
            cut = reflect(cut, right - left)
            assert len(cut) <= len(pairs)
            assert canonical(labels(right - left, edges(cut))) == canonical(original[left:right])
            count += 1
    return count


def selectors():
    cases = 0
    for n in range(1, 8):
        possible = [(a, c, width, sign) for width in range(1, 2*n + 1)
                    for a in range(2*n - width + 1) for c in range(a, 2*n - width + 1)
                    for sign in (-1, 1)]
        supports = []
        for p in possible:
            moves = [(min(x,y), max(x,y)) for x,y in edges([p]) if x != y]
            if moves and all(y == x + n for x,y in moves):
                supports.append(sum(1 << x for x in {x for x,_ in moves}))
        distance = [0] + [n + 1] * ((1 << n) - 1)
        for mask in range(1 << n):
            for added in supports:
                target = mask | added
                distance[target] = min(distance[target], distance[mask] + 1)
        for mask, actual in enumerate(distance):
            assert actual == (mask & ~(mask << 1)).bit_count()
            cases += 1
    return cases


def comb_tests(rng):
    cases = 0
    for primes in ((2,), (2,3), (2,3,5), (2,3,5,7)):
        n, size = len(primes), prod(primes)
        for _ in range(13):
            clauses = [tuple((rng.randrange(n), rng.randrange(2))
                             for _ in range(rng.randrange(4))) for _ in range(rng.randrange(9))]
            progressions = [(p,r) for p in primes for r in range(2,p)]
            for clause in clauses:
                stride = prod(primes[i] for i in {i for i,_ in clause})
                positions = [r for r in range(stride)
                             if all(r % primes[i] == 1 - val for i,val in clause)]
                assert len(positions) <= 1
                progressions.extend((stride,r) for r in positions)
            rows = [(size+i, size+i+1) for i in range(size-1)]
            for stride,r in progressions:
                rows.extend((i, size+i) for i in range(r,size,stride))
            sat = sum(all(any(w[i] == value for i,value in c) for c in clauses)
                      for w in product(range(2), repeat=n))
            assert len(set(labels(2*size, rows))) == 1 + sat
            cases += 1
    return cases


def track_tests(rng):
    tests = 0
    for _ in range(230):
        size = rng.randrange(4,105)
        raw = []
        for _ in range(rng.randrange(1,9)):
            width = rng.randrange(1,size+1)
            pair = (rng.randrange(size-width+1), rng.randrange(size-width+1), width,
                    rng.choice((-1,1)))
            stride = rng.randrange(1,10)
            raw.append((pair, stride, rng.randrange(stride)))
        common = lcm(*(s for _,s,_ in raw))
        order = sorted(range(size), key=lambda x: (x % common, x))
        idx = {x: i for i,x in enumerate(order)}
        pieces = []
        direct = []
        for p,s,residue in raw:
            groups = {}
            for x in range(p[0],p[0]+p[2]):
                if x % s == residue:
                    y = image(p, x)
                    direct.append((x,y))
                    groups.setdefault(x % common, []).append((idx[x],idx[y]))
            for block in groups.values():
                ys = [y for _,y in block]
                q = (block[0][0], min(ys), len(block), p[3])
                assert edges([q]) == block
                pieces.append(q)
        source = labels(size,direct)
        assert canonical(labels(size,edges(pieces))) == canonical([source[i] for i in order])
        tests += 1
    return tests


if __name__ == '__main__':
    rng = Random(918270)
    print(f"{restriction_tests(rng)} terminal restrictions, {selectors()} exact selector costs, "
          f"{comb_tests(rng)} CRT combs, {track_tests(rng)} strided track decompositions")
