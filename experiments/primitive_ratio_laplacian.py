"""Exact controls for invariant ratio coordinates and unrestricted partition counts."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from random import Random


def generator(p):
    return next(g for g in range(1, p) if len({pow(g, j, p) for j in range(p-1)}) == p-1)


def scalar_entry(index, exponent):
    return -1 if not exponent else int(index == exponent)


def local_checks():
    checks = 0
    for p in (3, 5, 7, 11, 13):
        m, omega = p-1, generator(p)
        ratio = lambda a, b: a * pow(b, -1, p) % p
        for a, b in product(range(p), repeat=2):
            entry = lambda i, j: scalar_entry(i, a) * scalar_entry(j, b)
            table = [sum(Q(entry(r*j % p, j), m) for j in range(1, p)) for r in range(1, p)]
            expected_hits = 0
            for r in range(1, p):
                literal = []
                for i in range(1, p):
                    j = ratio(i, r)
                    literal.append(entry(i, j)-entry(omega*i % p, j)-entry(i, omega*j % p)
                                   + entry(omega*i % p, omega*j % p))
                want = 2*table[r-1]-table[omega*r % p-1]-table[ratio(r, omega)-1]
                assert sum(literal, Q(0))/m == want
                expected_hits += Q(sum(v != 0 for v in literal), m)
                expected_value = (p*table[(-r) % p-1]-sum(table))
                direct = 1 if a == b == 0 else (-Q(1, m) if (a+b*r) % p else 1)
                assert expected_value == direct
            anchor_hit = Q(sum(entry(i, i) != 0 for i in range(1, p)), m)
            w = max(1, Q(m-1, 4))
            cap = Q(5, 2) if p == 3 else Q(5, 4) if p == 5 else 1
            assert anchor_hit + w*expected_hits <= cap
            checks += 1
    return checks


def inverse_laplacian(p):
    m, o = p-1, generator(p)
    inds = [pow(o, k, p) for k in range(m)]
    # Dirichlet Green kernel for the cycle cut at exponent zero.
    return {0: {r: 1 for r in inds}, **{
        s: {r: Q(min(i, j)*(m-max(i, j)), m) for i, r in enumerate(inds)}
        for j, s in enumerate(inds)}}


def anchored_coordinates(f, p):
    o = generator(p)
    return {0: f[1], **{r: 2*f[r]-f[r*o % p]-f[r*pow(o, -1, p) % p]
                         for r in range(1, p)}}


def tensor_tests():
    rng = Random(9181)
    primes = (3, 5, 7)
    dom = [list(range(1, p)) for p in primes]
    labels = [list(range(p)) for p in primes]
    keys = list(product(*dom))
    inverse = [inverse_laplacian(p) for p in primes]
    direct = 0
    for trial in range(6):
        terms = [[{r: Q(rng.randrange(-2, 3)) for r in d} for d in dom] for _ in range(3)]
        hats = [[anchored_coordinates(f, p) for f, p in zip(term, primes)] for term in terms]
        coords = {out: sum(prod(h[k] for h, k in zip(term, out)) for term in hats)
                  for out in product(*labels)}
        for ratio in keys:
            true = sum(prod(p*f[-r % p]-sum(f.values()) for r, p, f in zip(ratio, primes, term))
                       for term in terms)
            got = Q(0)
            for ks, v in coords.items():
                if v:
                    cols = [g[k] for g, k in zip(inverse, ks)]
                    got += v*prod(p*f[-r % p]-sum(f.values()) for f, r, p in zip(cols, ratio, primes))
            assert got == true
            direct += 1
    return direct


def partitions(n):
    accumulated = [()]
    for i in range(n):
        nxt = []
        for parts in accumulated:
            nxt.append(parts + ((i,),))
            for j in range(len(parts)):
                nxt.append(parts[:j] + (parts[j] + (i,),) + parts[j+1:])
        accumulated = nxt
    return sorted(accumulated, key=len)


def refines(a, b):
    return all(any(set(group) <= set(other) for other in b) for group in a)


def vanishes(taps, primes, ratios):
    residues = [[(a+b*r) % p for r, p in zip(ratios, primes)] for a, b, c in taps]
    return all(sum(c*prod(scalar_entry(i, j) for i, j in zip(indices, cols))
                   for (a, b, c), cols in zip(taps, residues)) == 0
               for indices in product(*(range(1, p) for p in primes)))


def partition_count(taps, primes):
    small = [p for p in primes if p <= len(taps)]
    large = [p for p in primes if p > len(taps)]
    ps = partitions(len(taps))
    exact = {}
    for partition in ps:
        vals = []
        for p in large:
            prescribed = None
            for block in partition:
                x, y, _ = taps[block[0]]
                for i in block:
                    a, b, _ = taps[i]
                    slope, rhs = (b-y) % p, (x-a) % p
                    if slope:
                        forced = rhs*pow(slope, -1, p) % p
                        if not forced or (prescribed is not None and prescribed != forced):
                            prescribed = 0
                        else:
                            prescribed = forced
                    elif rhs:
                        prescribed = 0
            vals.append(p-1 if prescribed is None else int(prescribed != 0))
        exact[partition] = prod(vals) - sum(n for q, n in exact.items() if refines(partition, q))
    assert all(v >= 0 for v in exact.values()) and sum(exact.values()) == prod(p-1 for p in large)
    answer = 0
    for ratios in product(*(range(1, p) for p in small)):
        for partition, count in exact.items():
            if count and all(vanishes([taps[i] for i in block], small, ratios) for block in partition):
                answer += count
    return answer


def raw_cases():
    rng = Random(6129)
    primes = (3, 5, 7)
    length = prod(primes)
    cases = 0
    positives = 0
    for k in (2, 3, 4, 5):
        for _ in range(15):
            r = rng.randrange(1, length)
            taps = [(rng.randrange(length), rng.randrange(length), rng.choice((-1, 1))) for _ in range(k)]
            if cases % 2 == 0:
                # Pairs of exactly opposing terms at a planted relative ratio.
                for j in range(1, k, 2):
                    a, b, c = taps[j-1]
                    v = rng.randrange(length)
                    taps[j] = ((a+(b-v)*r) % length, v, -c)
                if k % 2:
                    taps[-1] = (0, 0, 0)
            true = sum(vanishes(taps, primes, ratios)
                       for ratios in product(*(range(1, p) for p in primes)))
            assert true == partition_count(taps, primes)
            cases += 1
            positives += true > 0
    return cases, positives


def geometry_cases():
    rng = Random(622)
    primes = (7, 11, 13)
    ratios = list(product(*(range(1, p) for p in primes)))
    checked = positive = 0
    for i in range(80):
        taps = {}
        for j in range(3):
            a, b = rng.randrange(-5, 6), rng.randrange(-4, 5)
            c = rng.choice((-2, -1, 1, 2))
            taps[a, b] = taps.get((a, b), 0) + c
            if i % 2:
                u, v = rng.choice((1, 2, 3)), rng.choice((-2, 1, 2))
            else:
                u, v = (2, -1) if i % 4 == 0 else (7, -1)
            taps[a+u, b+v] = taps.get((a+u, b+v), 0) - c
        taps = {key: c for key, c in taps.items() if c}
        if not taps:
            continue

        def zero(rs):
            groups = {}
            for (a, b), c in taps.items():
                key = tuple((a+b*r) % p for r, p in zip(rs, primes))
                groups[key] = groups.get(key, 0) + c
            return not any(groups.values())

        ds = [(a-c, b-d) for a, b in taps for c, d in taps if (a, b) != (c, d)]
        assert max(abs(a*d-b*c) for a, b in ds for c, d in ds) < prod(primes)
        generated = set()
        for u, v in ds:
            k = gcd(u, v)
            a, b = u//k, v//k
            generated.add(tuple(-a*pow(b, -1, p) % p if (a*b) % p else 1 for p in primes))
        real = any(zero(rs) for rs in ratios)
        assert any(zero(rs) for rs in generated) == real
        positive += real
        checked += 1
    return checked, positive


def main():
    local = local_checks()
    transformed = tensor_tests()
    raw, positives = raw_cases()
    geometric, geom_yes = geometry_cases()
    print(f"{local} local anchor/contrast and orbit-mean tests; "
          f"{transformed} exact tensor reconstructions; {raw} raw partition counts "
          f"({positives} nonempty); {geometric} determinant-bounded decisions ({geom_yes} nonempty).")


if __name__ == "__main__":
    main()
