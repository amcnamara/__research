"""Exact reply likelihoods and independently sampled circuit tests on fixed signed orbits."""

from fractions import Fraction as F
from math import prod, sqrt
from random import Random

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from synthesizing_pauli_clause_updates import parity
from thermal_challenges_on_retained_syndrome_circuits import circuit_error_probability, relative_reply, certify_orbit


def exact_laws(rng):
    count = 0
    for n in range(3, 7):
        for _ in range(12):
            rows = [rng.randrange(1, 1 << n) for _ in range(n+3)]
            signs = rng.getrandbits(len(rows))
            weights = [F(rng.randrange(1, 5), 5) for _ in rows]
            observed = sum(1 << j for j in rng.sample(range(len(rows)), 3))
            total = F(0)
            reported = {}
            for x in range(1 << n):
                errs = signs ^ sum(parity(x & row) << j for j,row in enumerate(rows))
                mass = prod(weights[j] for j in indices(errs))
                reported[errs & observed] = reported.get(errs & observed, 0)+mass
                total += mass
            for choose in range(8):
                y = sum(1 << j for k,j in enumerate(indices(observed)) if choose >> k & 1)
                independent = prod((weights[j] if y >> j & 1 else 1)/(1+weights[j]) for j in indices(observed))
                ratio = relative_reply(rows, signs, weights, observed, y)
                assert ratio*independent == reported.get(y,0)/total
                count += 1
    return count


def circuit_geometry(rng):
    tests = 0
    for n in range(3, 10):
        weights = [F(rng.randrange(1, 9), 9) for _ in range(n)]
        for size in range(1, n+1):
            measured = sum(1 << j for j in rng.sample(range(n), size))
            p = [circuit_error_probability(weights, measured, h) for h in (0, 1)]
            for h in (0, 1):
                law = {word:prod(weights[j] for j in indices(word)) for word in range(1 << n) if parity(word) == h}
                assert p[h] == sum(value for word,value in law.items() if parity(word & measured))/sum(law.values())
            u = [(1-w)/(1+w) for w in weights]
            a = prod(t for j,t in enumerate(u) if not measured >> j & 1)
            v = prod(u[j] for j in indices(measured))
            assert p[1]-p[0] == (1-v*v)*a/(1-v*v*a*a)
            sine2 = (1-v*v)*a*a/(1-v*v*a*a)
            cosine = sqrt(float(p[0]*p[1])) + sqrt(float((1-p[0])*(1-p[1])))
            assert abs(float(sine2)+cosine*cosine-1) < 1e-14
            common = F(255,257)
            top = sum(common**(2*j) for j in range(n-size,n))
            full = sum(common**(2*j) for j in range(n))
            assert top/full <= F(size,n)
            assert top/full == (1-common**(2*size))*common**(2*(n-size))/(1-common**(2*n))
            tests += 1
    return tests


def fixed_candidates(rng):
    rows = [1,2,4,8,16,3,7,15,31]
    _, deps = fundamental(rows)
    intended = 0b100001001
    tests = []
    for common in (False, True):
        counts = []
        for differing in (None, 0, 1, 2, 3):
            actual = intended if differing is None else intended ^ (1 << (deps[differing].bit_length()-1))
            calls = 0
            def observe(members, marked, weights):
                nonlocal calls
                calls += 1
                sub = sum(1 << j for j in members)
                p = circuit_error_probability(weights, 1 << members.index(marked), parity(sub & actual))
                return int(rng.randrange(p.denominator) < p.numerator)
            assert certify_orbit(rows,intended,observe,common=common,confidence_bits=12) == (differing is None)
            counts.append(calls)
        tests.append(counts)
    return tests


if __name__ == "__main__":
    rng = Random(240582)
    print("Relative likelihoods, circuit geometries and coherent angles", exact_laws(rng), circuit_geometry(rng))
    print("Single-row calls validating the intended or rejecting four alternative cosets", fixed_candidates(rng))
    u = F(255,257)
    for n in (61, 1024, 4096):
        separate_inverse = u**(-2*(n-1))
        common_inverse = separate_inverse*(1-u**(2*n))/(1-u*u)
        print("Circuit length and inverse squared optimal Hellinger sines", n, float(separate_inverse), float(common_inverse))
