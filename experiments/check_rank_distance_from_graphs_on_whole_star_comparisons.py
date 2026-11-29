"""Check rank perturbations by the distinct syndromes of short independent cycles."""

from itertools import combinations, product
from math import comb
from random import Random

from optimizing_whole_star_failures_on_linear_interfaces import subset_xors, tagged_insert
from readout_frontier import basis_insert


def rank(columns):
    pivots = {}
    for col in columns:
        basis_insert(pivots, col)
    return len(pivots)


def kernel(columns):
    echelon = {}
    masks = []
    for i, col in enumerate(columns):
        dependence = tagged_insert(echelon, col, 1 << i)
        if dependence:
            masks.append(dependence)
    return masks


def transpose(rows, length):
    return [sum(((row >> i) & 1) << j for j, row in enumerate(rows)) for i in range(length)]


def short_basis(columns):
    pivots = {}
    chosen = []
    for mask in sorted(subset_xors(kernel(columns))[1:], key=int.bit_count):
        if basis_insert(pivots, mask):
            chosen.append(mask)
    return chosen


def lower_checks(base, relations, perturb):
    received = [a ^ b for a, b in zip(base, perturb)]
    actual = rank(perturb)
    distance = min((v.bit_count() for v in subset_xors(kernel(received))[1:]),
                   default=len(received)+1)
    values = subset_xors(received)
    tags = [values[mask] for mask in relations]
    checks = 0
    for length in sorted({x.bit_count() for x in relations}):
        short = [tag for tag, mask in zip(tags, relations) if mask.bit_count() <= length]
        t = min((distance-1)//length, len(short))
        bound = sum(comb(len(short), j) for j in range(t//2+1))
        assert (1 << actual) >= bound and actual >= t
        syndromes = set()
        for j in range(t//2+1):
            for part in combinations(short, j):
                s = 0
                for val in part:
                    s ^= val
                assert s not in syndromes
                syndromes.add(s)
        assert len(syndromes) == bound
        checks += 1
    return checks


def finite():
    k4 = [(1 << u) ^ (1 << v) for u, v in combinations(range(4), 2)]
    examples = [k4, transpose(kernel(k4), len(k4))]
    k33 = [(1 << u) ^ (1 << v) for u in range(3) for v in range(3,6)]
    signed_k5 = [(1 << u) ^ (1 << v) ^ (1 << 5) for u, v in combinations(range(5), 2)]
    examples += [k33, transpose(kernel(k33), len(k33)), signed_k5, [0]*7]
    rng = Random(38122)
    matrices = constraints = 0
    for base in examples:
        relations = short_basis(base)
        assert len(relations) == len(base) - rank(base)
        if len(base) == 6:
            perturbations = product((0, 2, 16, 18), repeat=6)
        else:
            high = 1 << max(x.bit_length() for x in base)
            perturbations = [tuple(rng.randrange(8) * high ^ rng.randrange(4) for _ in base)
                             for _ in range(240)]
        for perturb in perturbations:
            constraints += lower_checks(base, relations, perturb)
            matrices += 1
    # Cubic projective points saturate the radius-one Hamming inequality.
    for d in range(2, 11):
        columns = list(range(1, 1 << d))
        assert all(columns) and len(set(columns)) == len(columns)
        assert columns[0] ^ columns[1] == columns[2]
        assert 1 + len(columns) == 1 << rank(columns)
    return matrices, constraints


def original_scales():
    degree = 3571320
    tests = 0
    for exponent in (2048, 4096, 8192):
        lift = degree << exponent
        for old in (1, 1 << (exponent//8), 1 << (exponent//4)):
            p = old * lift
            n = 60*p//degree
            b = lift//(100*degree)**64//20
            for retained in (16*n, p, 19*p):
                ell = 2*retained.bit_length()+1
                # Use a power of two below min(b,M^(4/5)).
                a = min(b, 1 << (4*(retained.bit_length()-1)//5))
                assert b <= retained//8
                for length, available, dual in ((ell, retained//(2*ell), False),
                                                 (2, retained//16, True)):
                    j = a//(2*length)
                    lower = j*((available//j).bit_length()-1)
                    certified = min(retained//16, lower)
                    assert 100*certified >= a * ((retained.bit_length()-1) if dual else 1)
                    tests += 1
    return tests


if __name__ == "__main__":
    print("Perturbed labelled matrices and short-basis bounds", finite())
    print("Original-parameter rank bounds at three retentions", original_scales())
