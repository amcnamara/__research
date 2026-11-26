"""Finite permutation and signed-frame checks for odd-permutation-cover-cutoffs.md."""
from collections import Counter
from itertools import permutations
from math import factorial, gcd, lcm, prod
from random import Random


def odd_partitions(total, first=1):
    if total == 0:
        yield ()
    for part in range(first, total + 1, 2):
        for tail in odd_partitions(total - part, part):
            yield (part,) + tail


def class_size(parts):
    counts = Counter(parts)
    centralizer = prod(length**count * factorial(count) for length, count in counts.items())
    if max(counts.values()) == 1:
        centralizer *= 2
    return factorial(sum(parts)) // centralizer


def compose(p, q):
    return tuple(p[x] for x in q)


def inverse(p):
    result = list(p)
    for x, y in enumerate(p):
        result[y] = x
    return tuple(result)


def sizes(p):
    seen = set()
    for x in range(len(p)):
        if x in seen:
            continue
        start = x
        length = 0
        while x not in seen:
            seen.add(x)
            x = p[x]
            length += 1
        assert x == start
        yield length


def power(p, k):
    result = tuple(range(len(p)))
    while k:
        if k & 1:
            result = compose(result, p)
        p = compose(p, p)
        k //= 2
    return result


def top(degree):
    n = degree - 1 if degree % 2 == 0 else degree - 2
    return tuple(range(1, n)) + (0,) + tuple(range(n, degree))


def check_classes():
    previous = 4
    count = 0
    for degree in range(5, 46):
        classes = {p: class_size(p) for p in odd_partitions(degree)}
        maximum = max(classes.values())
        n = max(sizes(top(degree)))
        assert [p for p, s in classes.items() if s == maximum] == [(1,) * (degree-n) + (n,)]
        assert maximum == factorial(degree) // (2*n) and maximum > previous
        previous = maximum
        count += len(classes)
    return count


def check_roots():
    total_permutations = 0
    for degree in range(5, 9):
        winding = 1 << (degree.bit_length() - 1)
        meridian = top(degree)
        n = max(sizes(meridian))
        counts = Counter()
        for p in permutations(range(degree)):
            t = power(p, winding)
            assert all(k % 2 for k in sizes(t))
            counts[t] += 1
            total_permutations += 1
        roots = [counts[power(meridian, j)] for j in range(n)]
        assert roots[1] == factorial(degree - n)
        for ell in range(n):
            assert sum(roots[(q + winding * ell) % n] for q in range(1, 2*n, 2)) == sum(roots)
    return total_permutations


def check_extensions():
    total = 0
    for degree in range(3, 6):
        group = list(permutations(range(degree)))
        winding = 1 << (degree.bit_length() - 1)
        powers = {t: power(t, winding) for t in group}
        for longitude in group:
            lp = powers[longitude]
            ilp = inverse(lp)
            for t in group:
                m = compose(powers[t], ilp)
                if compose(m, longitude) == compose(longitude, m):
                    assert all(k % 2 for k in sizes(m))
                    total += 1
        for m in group:
            order = lcm(*sizes(m))
            if order % 2:
                for longitude in group:
                    if compose(longitude, m) != compose(m, longitude):
                        continue
                    for q in (1, 3, 5):
                        j = q * pow(winding, -1, order) % order
                        t = compose(longitude, power(m, j))
                        assert powers[t] == compose(power(m, q), powers[longitude])
    return total


def crossing(first, second, c):
    v = compose(compose(second, c), inverse(second))
    return second, compose(compose(inverse(v), first), c)


def check_twists():
    rng = Random(429813)
    probe_lengths = []
    for degree in (5, 6, 8, 10, 28):
        c = top(degree)
        n = max(sizes(c))
        identity = tuple(range(degree))
        best = None
        for _ in range(3000):
            trial = list(identity)
            rng.shuffle(trial)
            if (degree - len(list(sizes(trial)))) % 2:
                trial[0], trial[1] = trial[1], trial[0]
            g = tuple(trial)
            v = compose(compose(g, c), inverse(g))
            if v == c:
                continue
            order = lcm(*sizes(compose(c, v)))
            if gcd(2*order, n) != 1:
                continue
            k = 2*order*pow(2*order, -1, n)
            if best is None or k < best[0]:
                best = (k, g)
            if k == n+1:
                break
        assert best is not None
        k, g = best
        probe_lengths.append((degree, k))
        for pair, unit in [((identity, g), True), ((identity, identity), False)]:
            original = list(pair) * (k // 2)
            frames = original.copy()
            for _ in range(k):
                for j in range(k-1):
                    frames[j], frames[j+1] = crossing(frames[j], frames[j+1], c)
            displacement = power(c, k) if unit else identity
            assert frames == [compose(f, displacement) for f in original]
            assert k*k % n == 1
    return probe_lengths


def check_filling():
    checked = 0
    for degree in range(5, 61):
        n = degree - (1 if degree % 2 == 0 else 2)
        winding = 1 << (degree.bit_length()-1)
        e = -pow(winding, -1, n) % n
        for h in (0, 1, 2, 7, 31):
            histogram = Counter()
            for x, count in ((0, 1), (e, h)):
                for y, other in ((0, 1), (-e, h)):
                    histogram[(x+y) % n] += count*other
            assert sum(count for ell, count in histogram.items() if (1+winding*ell) % n == 0) == h
            checked += 1
    return checked


if __name__ == "__main__":
    print("Odd partitions, degrees 5–45:", check_classes())
    print("Permutations checked for roots, degrees 5–8:", check_roots())
    print("Literal compatible cable pairs, degrees 3–5:", check_extensions())
    print("Positive product-one full-twist probes (degree, strands):", check_twists())
    print("Filled ribbon-double histograms, degrees 5–60:", check_filling())
