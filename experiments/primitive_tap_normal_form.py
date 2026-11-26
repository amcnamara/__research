"""Literal canonical-exponent restrictions and two-root Walsh normal forms."""

from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from relative_cyclotomic_roots import legendre


def canonical_entry(index, exponent):
    return -1 if exponent == 0 else int(index == exponent)


def slice_atom(indices, a, b):
    positive_a, negative_a, positive_b, negative_b = indices
    costs = [canonical_entry(i, a) * canonical_entry(j, b)
             for i in (positive_a, negative_a) for j in (positive_b, negative_b)]
    return Q(sum(costs), 4), Q(costs[0] - costs[1] - costs[2] + costs[3], 4)


def local_checks():
    checked = 0
    for p in (3, 5, 7, 11):
        positive = [a for a in range(1, p) if legendre(a, p) == 1]
        negative = [a for a in range(1, p) if legendre(a, p) == -1]
        d = len(positive)
        w = max(1, d*d - 1)
        slices = list(product(positive, negative, positive, negative))
        for a, b in product(range(p), repeat=2):
            support = 0
            for indices in slices:
                x, y = slice_atom(indices, a, b)
                support += int(x != 0) + w * int(y != 0)
            expected = Q(1+w, d*d) if a and b else Q(1, d) if a or b else 1
            assert Q(support, len(slices)) == expected
            checked += 1
    return checked


def local_gauss(p):
    # Local exponents, with X here denoting the primitive p-root.
    g = {0: -1, **{a: -2 for a in range(1, p) if legendre(a, p) == -1}}
    return {(a, b): Q(legendre(-1, p) * x * y, p)
            for a, x in g.items() for b, y in g.items()}


def normal_form(primes, walsh):
    taps = {}
    for bits, coef in walsh.items():
        atoms = [local_gauss(p) if used else {(0, 0): 1}
                 for p, used in zip(primes, bits)]
        for terms in product(*(a.items() for a in atoms)):
            key = tuple(i for i, _ in terms)
            taps[key] = taps.get(key, 0) + coef * prod(v for _, v in terms)
    return {i: v for i, v in taps.items() if v}


def test_branching():
    rng = Random(313)
    cases = 0
    primitives = 0
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29)
    for n in range(2, len(primes)+1):
        masks = list(range(1 << n))
        for _ in range(8):
            table = {s: rng.randrange(-6, 7) for s in rng.sample(masks, min(16, len(masks)))}
            table = {s: c for s, c in table.items() if c}
            values = [sum(c * (-1)**((s & x).bit_count()) for s, c in table.items())
                      for x in masks]
            for k in range(1, n+1):
                initial = (1 << k)-1
                tail = 0
                for s in table:
                    residual = s & ~initial
                    if residual.bit_count() >= 2:
                        tail |= residual
                branch = initial | tail
                best, ties = None, 0
                for word in (x for x in masks if not (x & ~branch)):
                    constant = 0
                    unary = {i: 0 for i in range(n) if not ((branch >> i) & 1)}
                    for s, c in table.items():
                        adjusted = c * (-1)**((s & word).bit_count())
                        rest = s & ~branch
                        if rest:
                            assert rest & (rest-1) == 0
                            unary[rest.bit_length()-1] += adjusted
                        else:
                            constant += adjusted
                    val = constant - sum(abs(x) for x in unary.values())
                    count = 2**sum(x == 0 for x in unary.values())
                    if best is None or val < best:
                        best, ties = val, count
                    elif val == best:
                        ties += count
                assert (best, ties) == (min(values), values.count(min(values)))
                cases += 1
    for a, b, c in product((0, 1), repeat=3):
        penalties = [a*b - 2*a*z - 2*b*z + 3*z + z*c for z in (0, 1)]
        assert min(penalties) >= 0 and penalties.count(0) == 1-a*b*c
        primitives += 1
    return cases, primitives


def main():
    entries = local_checks()
    rng = Random(6131)
    cases = checks = 0
    for primes in ((3, 5), (5, 7), (3, 5, 7)):
        n = len(primes)
        labels = list(product((0, 1), repeat=n))
        for _ in range(12):
            spectrum = {bits: Q(rng.randrange(-3, 4), rng.randrange(1, 4))
                        for bits in rng.sample(labels, rng.randrange(1, len(labels)+1))}
            spectrum = {bits: v for bits, v in spectrum.items() if v}
            taps = normal_form(primes, spectrum)
            weights = [max(1, ((p-1)//2)**2 - 1) for p in primes]
            measure = sum(prod(w**b for w, b in zip(weights, bits)) for bits in spectrum)
            assert measure <= (2 if 3 in primes else 1) * len(taps)
            for trial in range(2):
                slices = []
                for p in primes:
                    pos = [a for a in range(1, p) if legendre(a, p) == 1]
                    neg = [a for a in range(1, p) if legendre(a, p) == -1]
                    slices.append(tuple(rng.choice(v) for v in (pos, neg, pos, neg)))
                out = {bits: Q(0) for bits in labels}
                for key, coef in taps.items():
                    atoms = [slice_atom(s, a, b) for s, (a, b) in zip(slices, key)]
                    for bits in labels:
                        out[bits] += coef * prod(atom[b] for atom, b in zip(atoms, bits))
                for bits in labels:
                    scale = prod(Q(legendre(-1, p), p)**b for p, b in zip(primes, bits))
                    assert out[bits] == scale * spectrum.get(bits, 0)
                    checks += 1
            cases += 1
    branches, gadgets = test_branching()
    print(f"{entries} exact expected-support calculations; {cases} sparse normal forms; "
          f"{checks} tensor coefficient round trips; {branches} exact branch minima and counts; "
          f"{gadgets} parsimonious clause rows.")


if __name__ == "__main__":
    main()
