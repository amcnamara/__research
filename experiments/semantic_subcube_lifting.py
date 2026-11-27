"""Finite checks of common sections of binary bijunctive masks and ternary rank loss."""
from itertools import combinations, product
from random import Random


def compress(word, sites):
    return sum(((word >> site) & 1) << j for j, site in enumerate(sites))


def reduced(words, n):
    if not words:
        return False
    cols = [{(x >> i) & 1 for x in words} for i in range(n)]
    if any(len(c) < 2 for c in cols):
        return False
    return all(len({compress(x, pair) for x in words}) >= 3 for pair in combinations(range(n),2))


def section_test(words, n, body, selector):
    hidden = sorted(set(range(n)).difference(body,selector))
    if len({compress(x,body) for x in words}) != 1 << len(body):
        return 0
    groups = {}
    for x in words:
        s, b, h = [compress(x,sites) for sites in (selector,body,hidden)]
        groups.setdefault(s,{}).setdefault(h,set()).add(b)
    chosen = []
    for hs in groups.values():
        union = set.union(*hs.values())
        assert len(union) == 1 << sum(len({(b >> i) & 1 for b in union}) == 2 for i in range(len(body)))
        good = next(h for h,bits in hs.items() if bits == union)
        chosen.append(good)
    profiles = [tuple((w >> j) & 1 for w in chosen) for j in range(len(hidden))]
    def passes(h):
        return all(((h >> j) ^ (h >> k)) & 1 == 0 for j,k in combinations(range(len(hidden)),2)
                   if profiles[j] == profiles[k])
    for hs in groups.values():
        assert set.union(*(bits for h,bits in hs.items() if passes(h))) == set.union(*hs.values())
    return len(chosen)


def bijunctive_exhaustion():
    # Enumerate all four-site relations as intersections of binary forbidden-pattern masks.
    n = 4
    full = (1 << (1 << n)) - 1
    relations = {full}
    for pair in combinations(range(n),2):
        for pattern in range(4):
            allowed = sum(1 << w for w in range(1 << n) if compress(w,pair) != pattern)
            relations |= {r & allowed for r in relations}
    count = 0
    for r in relations:
        words = [w for w in range(1 << n) if (r >> w) & 1]
        if reduced(words,n):
            count += section_test(words, n, [0,1], [2])
    return len(relations),count


def random_sections():
    rng = Random(4463)
    count = 0
    for _ in range(360):
        n = 7
        words = list(range(1 << n))
        for _ in range(rng.randrange(3,12)):
            i,j = rng.sample(range(n),2)
            bad = rng.randrange(4)
            words = [x for x in words if (((x >> i) & 1) + 2*((x >> j) & 1)) != bad]
        if reduced(words,n):
            count += section_test(words,n,[0,1,2],[3])
    return count


def subspaces(n):
    spaces = {frozenset({0})}
    for x in range(1,1 << n):
        spaces |= {s | {v ^ x for v in s} for s in spaces if x not in s}
    return spaces


def kernel_check():
    count = 0
    for n in range(1,6):
        for v in subspaces(n):
            if any((1 << i) in v for i in range(n)):
                continue
            for trits in product((1,2,3),repeat=n):
                masks = [sum((int(t == bit) << i) for i,t in enumerate(trits)) for bit in (1,2,3)]
                m1,m2,m3 = masks
                d = [w for w in range(1 << n) if w & (m1 | m3) in v and w & (m2 | m3) in v]
                assert len(d) <= len(v)
                if len(v) == len(d):
                    assert all((w & mask) in v for mask in masks for w in v)
                count += 1
    return count


if __name__ == '__main__':
    relations, sections = bijunctive_exhaustion()
    random_count = random_sections()
    kernels = kernel_check()
    print(f'{relations} four-site bijunctive tables; {sections} exhaustive and {random_count} '
          f'random feasible selector sections; {kernels} ternary kernel/projection tests passed')
