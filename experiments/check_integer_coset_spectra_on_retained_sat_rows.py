"""Signed 60-slot integral orbits, exact finite row retuning and calibrated syndrome tests."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, log, prod

from decoding_short_star_syndromes_for_phase_pair_products import ShortStarReader, row_sum
from whole_component_pivot_laws import binary_rank


def sign(value):
    return -1 if value.bit_count() % 2 else 1


def partition(weights, syndrome):
    even, odd = F(1), F(0)
    for w in weights:
        even, odd = even+w*odd, odd+w*even
    return (even, odd)[syndrome]


def error_character(weights, syndrome, chosen):
    u = [(1-w)/(1+w) for w in weights]
    selected = prod(a for i,a in enumerate(u) if chosen >> i & 1)
    omitted = prod(a for i,a in enumerate(u) if not (chosen >> i & 1))
    return (selected+(-1)**syndrome*omitted)/(1+(-1)**syndrome*prod(u))


def complete_row_control():
    n = 61
    edges = list(combinations(range(n), 2))
    rows = [sum(1 << j for j,e in enumerate(edges) if i in e) for i in range(n)]
    assert binary_rank(rows) == 60 and all(row.bit_count() == 60 for row in rows)
    reader = ShortStarReader(rows, len(edges))
    labels = (1 << 5) | 1
    syndrome = 1
    def moment(sites, weights):
        chosen, residual = reader.peel(sites)
        if residual or chosen.bit_count() > 2:
            return F(0)
        assert row_sum(rows, chosen) == sites
        return sign(labels & chosen)*error_character(weights, syndrome, chosen)
    weights = [F(1+(j % 4), 7+(j % 5)) for j in range(n)]
    baseline = partition(weights, syndrome)
    checks = 0
    for j in (0, 1, 5, 16, 60):
        first, second, changed = (weights.copy() for _ in range(3))
        first[j], second[j], changed[j] = F(1), F(2), 3*weights[j]/5
        z1, z2 = partition(first, syndrome), partition(second, syndrome)
        scale = changed[j]/weights[j]
        p = (1-sign(labels & (1 << j))*moment(rows[j], weights))/2
        assert partition(changed, syndrome)/baseline == 1+(scale-1)*p
        for sites in [0, 1, *rows]:
            current = moment(sites, weights)
            mixed = (current-sign(labels & (1 << j))*moment(sites ^ rows[j], weights))/2
            assert moment(sites,changed) == (current+(scale-1)*mixed)/(1+(scale-1)*p)
            # Both unnormalized numerator and denominator are exactly affine in this row weight.
            numerator_slope = z2*moment(sites,second)-z1*moment(sites,first)
            derivative = weights[j]*(numerator_slope-current*(z2-z1))/baseline
            assert derivative == mixed-current*p
            checks += 1

    # Strict positivity for one real Gram block and one unrepresented site.
    indices = [0, *rows[:8], 1]
    gram = [[moment(s ^ t, weights) for t in indices] for s in indices]
    for j in range(len(indices)):
        assert gram[j][j] > 0
        for i in range(j+1, len(indices)):
            factor = gram[i][j]/gram[j][j]
            for k in range(j+1, len(indices)):
                gram[i][k] -= factor*gram[j][k]
    for sparse in ((), (0,), (3, 8)):
        active = [w if i in sparse else F(1) for i,w in enumerate(weights)]
        for chosen in (0, 1, 8, 1 << 8, (1 << 3) | (1 << 8), (1 << 45) | (1 << 60)):
            assert error_character(active, 0, chosen) == error_character(active, 1, chosen)
    multiplicity = 1 << (len(edges)-60)
    cold, curves = [F(1, 256)]*n, []
    for parity in (0, 1):
        coefficients = [multiplicity*comb(n,k)*int(k % 2 == parity) for k in range(n+1)]
        assert sum(coefficients) == 1 << len(edges)
        raw = sum(a*cold[0]**k for k,a in enumerate(coefficients))
        assert raw == multiplicity*partition(cold,parity)
        normalized = raw/F(1 << len(edges))
        curves.append((log(normalized.denominator)-log(normalized.numerator))/(n*log(256)))
    assert curves[1]-curves[0] > .004
    return len(edges), checks, len(indices), curves


def fixed_parity_checks():
    rows = [1, 2, 4, 8, 16, 3, 7, 15, 31]
    m = len(rows)
    images = [sum(((row & x).bit_count() % 2) << i for i,row in enumerate(rows)) for x in range(32)]
    depends = [mask for mask in range(1,1 << m) if row_sum(rows,mask) == 0]
    basis = []
    for word in depends:
        if binary_rank(basis+[word]) > len(basis):
            basis.append(word)
    assert len(basis) == m-5
    w = F(1, 7)
    table = [sum(w**(h ^ v).bit_count() for v in images)/len(images) for h in range(1 << m)]
    average = ((1+w)/2)**m
    assert sum(table)/len(table) == average
    tests = 0
    for count in range(len(basis)+1):
        for tests_kept in combinations(basis, count):
            for h in (0, 13, 257):
                allowed = [v for v in range(1 << m) if all(sign((v ^ h) & t) == 1 for t in tests_kept)]
                assert len(allowed) == 1 << (m-count)
                assert min(table[v] for v in allowed) <= sum(table[v] for v in allowed)/len(allowed) <= 2**count*average
                if count == len(basis):
                    assert {table[v] for v in allowed} == {table[h]}
                tests += 1
    return tests, len(depends)


if __name__ == "__main__":
    print("Named K61 sites, exact retunings/derivatives, Gram pivots, integer even/odd risks",
          complete_row_control(), flush=True)
    print("Syndrome-conditioned endpoint checks and nonzero dependencies", fixed_parity_checks(), flush=True)
