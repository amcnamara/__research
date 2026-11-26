"""Check component counts, norm-four Frobenius cycles and degree unweighting."""

from itertools import product
from math import isqrt, prod
from random import Random


def subspaces(dimension):
    spaces = {frozenset({0}): ()}
    for v in range(1, 1 << dimension):
        for old, basis in list(spaces.items()):
            if v not in old:
                new = old | {x ^ v for x in old}
                spaces.setdefault(new, basis + (v,))
    return spaces.values()


def component_count(orders, selected, code, extra):
    points = set(product(*(range(orders[i]) for i in selected),
                         range(1 << (len(code) + int(extra)))))
    generators = []
    for i in range(len(orders)):
        dx = tuple(int(i == j) for j in selected)
        ds = sum(((v >> i) & 1) << k for k, v in enumerate(code))
        generators.append((dx, ds))
    if extra:
        generators.append(((0,) * len(selected), 1 << len(code)))
    count = 0
    while points:
        queue = [points.pop()]
        count += 1
        while queue:
            p = queue.pop()
            for dx, ds in generators:
                target = tuple((p[k] + dx[k]) % orders[i]
                               for k, i in enumerate(selected)) + (p[-1] ^ ds,)
                if target in points:
                    points.remove(target)
                    queue.append(target)
    return count


def field4_mul(a, b):
    value = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return value ^ (7 if value & 4 else 0)


def check_quotients():
    primes = (3, 5, 7, 11)
    d = tuple(q if q % 4 == 1 else -q for q in primes)
    roots = []
    for radicand in d:
        constant = ((1 - radicand) // 4) % 2
        pair = tuple(t for t in range(4) if not (field4_mul(t, t) ^ t ^ constant))
        assert len(pair) == 2
        roots.append(pair)
    frobenius = sum((field4_mul(pair[0], pair[0]) == pair[1]) << i
                    for i, pair in enumerate(roots))
    comparisons = 0
    complete = 0
    for code in subspaces(4):
        cases = []
        for selected in product((0, 1), (2, 3)):
            before = component_count(tuple(q - 1 for q in primes), selected, code, False)
            after = component_count((2,) * 4, selected, code, True)
            assert before == after
            mask = sum(((frobenius >> i) & 1) << j for j, i in enumerate(selected))
            for j, v in enumerate(code):
                mask |= ((frobenius & v).bit_count() % 2) << (2 + j)
            mask |= 1 << (2 + len(code))
            points = range(1 << (3 + len(code)))
            cycles = {tuple(sorted((w, w ^ mask))) for w in points}
            assert all(a != b for a, b in cycles)
            cases.append(len(cycles))
            comparisons += 1
        for table in range(16):
            a4 = sum(c for j, c in enumerate(cases) if table >> j & 1)
            assert a4 == (1 << (2 + len(code))) * table.bit_count()
            complete += 1
    return comparisons, complete


def odd_primes(count):
    values = []
    t = 3
    while len(values) < count:
        if all(t % p for p in values if p <= isqrt(t)):
            values.append(t)
        t += 2
    return values


def check_rounding():
    rng = Random(1569)
    instances = 0
    for n in range(1, 7):
        k = 3 * n + 3
        primes = odd_primes(2 * n * k)
        blocks = []
        for i in range(n):
            even, odd = 1, 0
            for j in range(k):
                a, b = (q - 1 for q in primes[2*(i*k+j):2*(i*k+j)+2])
                even, odd = even*a + odd*b, even*b + odd*a
            blocks.append((even, odd))
        profiles = [prod(pair[(x >> i) & 1] for i, pair in enumerate(blocks))
                    for x in range(1 << n)]
        total = sum(profiles)
        for _ in range(32):
            table = rng.getrandbits(1 << n)
            weighted = sum(v for x, v in enumerate(profiles) if table >> x & 1)
            nearest = (2 * (1 << n) * weighted + total) // (2 * total)
            assert nearest == table.bit_count()
            instances += 1
    return instances


if __name__ == "__main__":
    components, factors = check_quotients()
    print(f"{components} original/quotient orbit comparisons; {factors} norm-four checks")
    print(f"{check_rounding()} exact weighted-degree rounding checks")
