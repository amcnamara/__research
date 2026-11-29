"""Check a native collision cell and its degree-three marginal-preserving replacement."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod

from check_paired_winding_at_native_junctions import integer_h
from check_sat_loss_at_five_row_junctions import clause_weight
from perfect_fano_winding import integer_weights


def packet(scope, favored, repeats):
    return [(scope, mask) for _ in range(repeats) for mask in range(8)
            if mask.bit_count() % 2 != favored]


def truth_counts(rows, word):
    counts = [0]*4
    for scope, mask in rows:
        corner = sum((word >> site & 1) << i for i, site in enumerate(scope))
        counts[(mask ^ corner).bit_count()] += 1
    return counts


def error_index(word, rhs1, rhs2):
    e = (word & 7).bit_count() % 2 ^ rhs1
    f = (word & 25).bit_count() % 2 ^ rhs2
    return 2*e + f


def cell(hs, length, far_length, rhs1, rhs2, background):
    # The first site is shared. Site 5 is the one hidden mediator.
    rows = [(scope, mask) for scope in ((0, 1, 2), (0, 3, 4))
            for mask in range(8) if background]
    rows += packet((0, 1, 2), rhs1, length) + packet((0, 3, 4), rhs2, length)
    rows += packet((1, 2, 5), 0, length)
    rows += packet((3, 4, 5), 1 ^ rhs1 ^ rhs2, far_length)
    # Each printed signed scope contributes the exact fixed-anchor H table
    # with its two closing-pad choices suppressed. Restoreable constants are common.
    weights = []
    for raw in range(32):
        total = 0
        for mediator in range(2):
            hist = truth_counts(rows, raw | (mediator << 5))
            total += prod(h**n for h, n in zip(hs, hist))
        weights.append(total)
    error_ids = [error_index(raw, rhs1, rhs2) for raw in range(32)]
    assert [error_ids.count(i) for i in range(4)] == [8]*4
    h0, h1, h2, h3 = hs
    odd = h1**3*h3
    r = F(h0*h2**3, odd)
    a, c = r**length, r**far_length
    b = (a+c)/(1+a*c)
    tau = a/b
    if far_length == 2*length:
        assert tau == 1-a+a*a
    factor = odd**(3*length+far_length) * (a+c)
    if background:
        factor *= (h0*h1**3*h2**3*h3)**2
    sectors = [factor, factor*tau, factor*tau, factor*a*a]
    assert all(weights[raw] == sectors[idx] for raw, idx in enumerate(error_ids))
    # Strip the common scale before comparing probabilities.
    scale = gcd(*weights)
    return tuple(w//scale for w in weights), tuple(error_ids)


def all_marginals(masses, reference, n, degree):
    total, comp = sum(masses), sum(reference)
    cases = 0
    for k in range(degree+1):
        for sites in combinations(range(n), k):
            mask = sum(1 << site for site in sites)
            if mask & 30 == 30:
                continue
            seen = set()
            for raw in range(1 << n):
                pattern = raw & mask
                if pattern in seen:
                    continue
                seen.add(pattern)
                ids = [w for w in range(1 << n) if w & mask == pattern]
                assert sum(masses[w] for w in ids)*comp == sum(reference[w] for w in ids)*total
                cases += 1
    return cases


def independent_reference(masses, error_ids):
    sectors = [sum(w for w, e in zip(masses, error_ids) if e == i) for i in range(4)]
    e0, e1 = sectors[0]+sectors[1], sectors[2]+sectors[3]
    f0, f1 = sectors[0]+sectors[2], sectors[1]+sectors[3]
    return tuple((e0, e1)[idx >> 1]*(f0, f1)[idx & 1] for idx in error_ids), sectors


def run():
    cells = full_words = marginal_tests = 0
    for decorated, cold in product((False, True), repeat=2):
        if cold:
            hs = integer_h(decorated)
        else:
            hs = integer_weights(tuple(clause_weight((1,)*k + (0,)*(3-k), F(1, 2), decorated)
                                           for k in range(4)))
        for length, far in ((1, 1), (1, 2), (2, 3)):
            for rhs1, rhs2 in product(range(2), repeat=2):
                masses, indices = cell(hs, length, far, rhs1, rhs2, rhs1 == rhs2)
                reference, sectors = independent_reference(masses, indices)
                marginal_tests += all_marginals(masses, reference, 5, 4)
                # Outer quartic contrasts separate the two visible laws.
                outer = [raw for raw in range(32) if (raw & 30).bit_count() % 2 == 0]
                assert sum(masses[i] for i in outer)*sum(reference) != sum(reference[i] for i in outer)*sum(masses)
                if cold and (length, far) == (1, 2):
                    den = sum(sectors)
                    p = F(sectors[2]+sectors[3], den)
                    assert F(33, 100) <= p < F(1, 2)
                    assert 0 < F(sectors[3], den) < F(1, 1 << 20)
                    r = F(hs[0]*hs[2]**3, hs[1]**3*hs[3])
                    delta = sum(abs(F(weight, den) - base) for weight, base in
                                zip(sectors, (F(1, 3), F(1, 3), F(1, 3), 0))) / 2
                    assert delta <= 4*r < F(1, 1 << 250)
                cells += 1
                full_words += 64
    # H_2(.33)>.91, log_2(3)<1.6 and h_2(P11)<.01 imply I(e;f)>.21 bits.
    assert 100**100 > 2**91 * 33**33 * 67**67
    assert 3**5 < 2**8 and F(22, 1 << 20) < F(1, 100)
    # Mutual information at the three-corner limit is log2(3)-4/3.
    # Continuity costs at most 3*h_2(delta)+delta*log2(3) < 1/1024.
    assert 3**3072 > 2**4867 and F(4867, 3072) - F(4, 3) - F(1, 1024) == F(1, 4)
    assert F(3*252 + 2, 1 << 250) < F(1, 1024)
    print(f"{cells} signed native cells, {full_words} assignments including the mediator, "
          f"{marginal_tests} complete marginal entries; both cold printers have I>1/4 bit")


if __name__ == "__main__":
    run()
