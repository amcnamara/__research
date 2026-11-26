"""Local affine-fiber compilation, actual cubic monomials and gap-CSP rounding."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from cubic_fourier_accuracy import phase_fourth


def compile_phase(m, linear, products, repeats):
    """(constant, variable mask) is an affine equation; (a,b) is a product."""
    width = repeats * (len(linear) + 2*len(products))
    n = m + width
    # The domain is proof bits then private bits. Dual variables start at n.
    terms = [(1 << i) | (1 << (n+i)) for i in range(m)]
    p = m
    for _ in range(repeats):
        for constant, mask in linear:
            pair = (1 << p) | (1 << (n+p))
            if constant:
                terms.append(pair)
            terms.extend(pair | (1 << i) for i in range(m) if mask >> i & 1)
            p += 1
        for a, b in products:
            # The two outputs are z+a*t, b*z.
            z, t = 1 << p, 1 << (p+1)
            u, v = 1 << (n+p), 1 << (n+p+1)
            terms.extend([u | z, u | t | (1 << a), v | z | (1 << b)])
            p += 2
    assert p == n and len(terms) == len(set(terms))
    groups = [(1 << m)-1, ((1 << n)-1) ^ ((1 << m)-1), ((1 << n)-1) << n]
    assert all((g & t).bit_count() <= 1 for g in groups for t in terms)
    return n, terms


def satisfied(word, linear, products):
    return (sum((mask & word).bit_count() % 2 == c for c, mask in linear)
            + sum(not ((word >> a & 1) and (word >> b & 1)) for a, b in products))


def check_fibers():
    rng = Random(30521)
    cases = full = fibers = 0
    for m, repeats, tests in [(1, 1, 2), (2, 1, 2), (2, 2, 1), (3, 2, 2), (4, 1, 3)]:
        for trial in range(10):
            linear, products = [], []
            for _ in range(tests):
                if rng.randrange(2):
                    linear.append((rng.randrange(2), rng.randrange(1 << m)))
                else:
                    products.append((rng.randrange(m), rng.randrange(m)))
            n, polys = compile_phase(m, linear, products, repeats)
            domain_mask = (1 << n)-1
            domains = [(t & domain_mask, t >> n) for t in polys]
            locations = []
            for x in range(1 << n):
                y = 0
                for term, output in domains:
                    if x & term == term:
                        y ^= output
                locations.append(y)
            counts = Counter(locations)
            for y, size in counts.items():
                w = y & ((1 << m)-1)
                assert size == 1 << (repeats*satisfied(w, linear, products))
            formula = Fraction(sum(4**(repeats*satisfied(w, linear, products))
                                   for w in range(1 << m)), 1 << (m+2*n))
            assert Fraction(sum(s**3 for s in counts.values()), 1 << (3*n)) == formula
            if 2*n <= 12 and trial < 5:
                bits = [sum(x & t == t for t in polys) % 2 for x in range(1 << (2*n))]
                assert phase_fourth(bits) == formula
                full += 1
            cases += 1
            fibers += len(counts)
    return cases, full, fibers


def check_rounding(vertices, alphabet, scopes, relations):
    """Test every Boolean multi-label word, including empty and even supports."""
    rng = Random(721)
    linear = [(1, ((1 << alphabet)-1) << (v*alphabet)) for v in range(vertices)]
    checked = 0
    instances = 0
    for allowed in relations:
        forbidden = [(u*alphabet+a, v*alphabet+b)
                     for (u, v), table in zip(scopes, allowed)
                     for a, b in product(range(alphabet), repeat=2)
                     if not (table >> (a*alphabet+b) & 1)]
        m = vertices*alphabet
        n, terms = compile_phase(m, linear, forbidden, 2)
        counts = [sum((t >> i) & 1 for t in terms) for i in range(2*n)]
        degree = max(sum((u == v) + (w == v) for u, w in scopes) for v in range(vertices))
        assert max(counts) <= max(1 + 2*(1+degree*alphabet), alphabet+1, 3)
        accepts = False
        for w in range(1 << m):
            labels = []
            for v in range(vertices):
                support = [a for a in range(alphabet) if w >> (v*alphabet+a) & 1]
                labels.append(rng.choice(support) if support else 0)
            bad_edges = sum(not (table >> (labels[u]*alphabet+labels[v]) & 1)
                            for (u,v), table in zip(scopes,allowed))
            bad_checks = len(linear)+len(forbidden)-satisfied(w, linear, forbidden)
            assert bad_edges <= max(1, degree)*bad_checks
            accepts |= not bad_checks
            checked += 1
        assert accepts == any(all(table >> (lab[u]*alphabet+lab[v]) & 1
                                  for (u,v), table in zip(scopes, allowed))
                              for lab in product(range(alphabet), repeat=vertices))
        instances += 1
    return instances, checked


if __name__ == '__main__':
    print('local systems, full Walsh transforms, realized fibers', check_fibers())
    cases = [check_rounding(2, 2, [(0, 1)], [(r,) for r in range(16)])]
    rng = Random(589)
    for alphabet in (2, 3):
        scopes = [(0, 1), (1, 2), (0, 1), (2, 2)]
        rels = [[rng.randrange(1 << (alphabet**2)) for _ in scopes] for _ in range(12)]
        cases.append(check_rounding(3, alphabet, scopes, rels))
    print('constraint graphs and Boolean roundings', tuple(map(sum, zip(*cases))))
