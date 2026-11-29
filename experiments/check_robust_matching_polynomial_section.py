"""Check the Boolean polynomial section on overlapping signed clauses and actual collision pairs."""

from collections import Counter, defaultdict
from itertools import combinations

from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift


CLAUSES = ((1, -2, 3), (-1, 3, -4), (-2, 4, -5))
N = 5
SIZE = 1 << N
ALL = (1 << SIZE) - 1


def coefficients(values):
    """Interpolate in the square-free real monomials on the original Boolean cube."""
    result = list(values)
    for i in range(N):
        for mask in range(SIZE):
            if mask & (1 << i):
                result[mask] -= result[mask ^ (1 << i)]
    return {m: c for m, c in enumerate(result) if c}


def interpolate(table):
    return coefficients([(table >> x) & 1 for x in range(SIZE)])


def multiply(a, b):
    result = Counter()
    for m, u in a.items():
        for n, v in b.items():
            result[m | n] += u*v
    return {m: c for m, c in result.items() if c}


def clause_failures():
    return [sum(1 << x for x in range(SIZE)
                if not any(((x >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in row))
            for row in CLAUSES]


def ideal_products(failures):
    tests = 0
    for row, failure in zip(CLAUSES, failures):
        scope = sum(1 << (abs(lit)-1) for lit in row)
        failed_sign = (-1)**sum(lit < 0 for lit in row)
        # The XOR relation g vanishes on the parity opposite the failed literal corner.
        g = coefficients([(-1)**((x & scope).bit_count()) + failed_sign for x in range(SIZE)])
        f = interpolate(failure)
        for mask in range(SIZE):
            mf = multiply({mask: 1}, f)
            literal = coefficients([2*failed_sign*((failure >> x) & 1)*int(x & mask == mask)
                                    for x in range(SIZE)])
            assert multiply(mf, g) == literal == {m: 2*failed_sign*c for m, c in mf.items()}
            tests += 1
    return tests


def run():
    lift = RobustMatchingLift(CLAUSES, hub_side=17)
    size = 2*lift.fibers
    words = []
    for x in range(SIZE):
        inputs = {i+1: (x >> i) & 1 for i in range(N)}
        words.append(lift.encode(inputs, common=0).to_bytes((size+7)//8, "little"))
    tables = [sum(((w[i//8] >> (i % 8)) & 1) << x for x, w in enumerate(words))
              for i in range(size)]
    supports = {}
    degrees = {}
    for t in set(tables):
        coefficients_t = interpolate(t)
        dependencies = [i for i in range(N)
                        if any(((t >> x) ^ (t >> (x ^ (1 << i)))) & 1 for x in range(SIZE))]
        supports[t] = sum(1 << i for i in dependencies)
        degrees[t] = max((m.bit_count() for m in coefficients_t), default=0)
        assert all(m & supports[t] == m for m in coefficients_t)
        assert len(dependencies) <= 3 and degrees[t] <= 3

    failures = clause_failures()
    assert len(set(failures)) == len(CLAUSES) and failures[0] & failures[2]
    loads = Counter()
    nonempty = defaultdict(list)
    neighbor_pairs = set()
    patterns = Counter()
    signed_rows = iter(lift.signed_rows())
    for g in range(len(lift.base)):
        masks = []
        for j in range(4):
            row = next(signed_rows)
            sites = tuple(abs(lit)-1 for lit in row)
            for a, b in combinations(sorted(sites), 2):
                pair = a*size+b
                assert pair not in neighbor_pairs
                neighbor_pairs.add(pair)
            a, b, c = sites
            error = tables[a] ^ tables[b] ^ tables[c]
            if sum(lit < 0 for lit in row) % 2 == 0:
                error ^= ALL
            masks.append(error)
            for site in sites:
                loads[site] += 1
                if error:
                    nonempty[site].append((4*g+j, error))
        patterns[tuple(masks)] += 1
    assert next(signed_rows, None) is None

    # Every pair absent from these lists has an identically zero factor. Linearity
    # (checked above) makes all remaining pairs distinct across physical sites.
    positives = defaultdict(list)
    products = set()
    for incident in nonempty.values():
        for (a, u), (b, v) in combinations(incident, 2):
            products.add(tuple(sorted((u, v))))
            if u & v:
                assert a//4 == b//4 and (u & v) in failures
                positives[u & v].append((a, b))
    assert set(positives) == set(failures)
    for group in positives.values():
        assert len(group) == 3
        flagged = sorted({r for pair in group for r in pair})
        assert len(flagged) == 3 and set(group) == set(combinations(flagged, 2))
    for u, v in products:
        assert multiply(interpolate(u), interpolate(v)) == interpolate(u & v)

    for x in range(SIZE):
        F = sum((t >> x) & 1 for t in failures)
        H = J = K = 0
        for masks, multiplicity in patterns.items():
            r = sum((t >> x) & 1 for t in masks)
            H += multiplicity*r
            J += multiplicity*max(0, r-1)
            K += multiplicity*r*(r-1)//2
        K_full = sum(len(pairs)*((t >> x) & 1) for t, pairs in positives.items())
        assert H - len(lift.crossings) == J == 2*F and K_full == K == 3*F

    return dict(original_words=SIZE, raw_sites=size, signed_rows=4*len(lift.base),
                maximum_site_dependence=max(v.bit_count() for v in supports.values()),
                maximum_site_degree=max(degrees.values()), distinct_site_functions=len(supports),
                potential_collision_pairs=sum(d*(d-1)//2 for d in loads.values()),
                nonzero_collision_pairs=sum(map(len, positives.values())),
                distinct_pair_products=len(products), ideal_products=ideal_products(failures))


if __name__ == "__main__":
    for key, value in run().items():
        print(key, value)
