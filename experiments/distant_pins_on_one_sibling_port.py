"""Finite controls for agreeing pin masks with different native port responses."""

from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod
from random import Random

from clamped_raw_word_gap import gate_sum
from interior_selector_marginal import W, bridge, mul, trace_chain
from packet_conditionals_at_fixed_raw_words import inside
from physical_cycle_wall_locations import packet


ROWS = ((1, -2, 3), (1, 4, 5), (-1, 3, 6), (2, 4, 6), (3, 5, 6), (2, -4, 5))
LITS = tuple(lit for row in ROWS for lit in row)
TARGET, HELPER = 0, 1
SIBLINGS = tuple(j for j, lit in enumerate(LITS) if abs(lit) == 1 and j != TARGET)
BITS = (0, 1)


def excess(word):
    failed = sum(not any(word[3*j+k] == (lit > 0) for k, lit in enumerate(row))
                 for j, row in enumerate(ROWS))
    counts = [(sum(word[j] for j, lit in enumerate(LITS) if abs(lit) == i),
               sum(abs(lit) == i for lit in LITS)) for i in range(1, 7)]
    return sum(word) - failed - sum(min(one, deg-one) for one, deg in counts)


def protected(mask, bit):
    word = list(mask)
    for j in SIBLINGS:
        word[j] = 1
    word[HELPER] = int(LITS[HELPER] > 0)
    word[TARGET] = bit
    return tuple(word)


def all_small_query_sets():
    n = len(LITS)
    cold, ones = protected([0]*n, 0), (1,)*n
    assert all(any(lit > 0 for lit in row) for row in ROWS)
    assert -excess((0,)*n) >= F(len(ROWS), 8)
    checked = 0
    for k in range(len(ROWS)-1):
        for reads in combinations([j for j in range(n) if j != TARGET], k):
            for b in BITS:
                hot = list(protected(ones, b))
                for j in reads:
                    hot[j] = cold[j]
                assert all(hot[j] == cold[j] for j in reads) and hot[TARGET] == b
                assert all(hot[j] for j in SIBLINGS) and hot[HELPER] == cold[HELPER]
                zeros = hot.count(0)
                assert excess(hot) >= 2*len(ROWS)-2*zeros >= 0
            checked += 1
    return checked


def calibrated_large_control():
    """Represent repeated disjoint proper YES blocks by one reference plus sparse edits."""
    copies = 15000
    local_n = len(LITS)
    zeros = (0,)*local_n
    ones = (1,)*local_n
    profiles = [excess(ones[:j] + zeros[j:]) for j in range(local_n+1)]
    e0, e1 = profiles[0], profiles[-1]
    first = max(0, -((max(profiles) + (copies-1)*e0) // (e1-e0)))
    level = first*e1 + (copies-first-1)*e0
    cut = next(j for j, v in enumerate(profiles) if level+v >= 0)
    baseline = level + profiles[cut]
    assert 0 <= baseline <= 2
    raw_and_clauses = 2*(6 + local_n + len(ROWS) + 2*local_n)*copies
    n = (isqrt(raw_and_clauses-1)+1)**2
    k_lo, k_hi = 21504, 21517  # a=1775*21504 and 1774 < 1/log2(2560/2559) < 1775
    budget = n // (12*k_hi)
    assert budget >= 6
    rng = Random(991)
    trials = 0
    for _ in range(30):
        # Read cold values along an adaptive transcript including protected sites.
        reads = list(SIBLINGS) + [HELPER]
        while len(reads) < budget:
            previous = int(reads[-1] in SIBLINGS)
            j = (rng.randrange(copies*local_n) + 137*previous) % (copies*local_n)
            if j != TARGET and j not in reads:
                reads.append(j)
        for b in BITS:
            changes = {j: int(j in SIBLINGS) for j in reads}
            changes.update({j: 1 for j in SIBLINGS})
            changes.update({TARGET: b, HELPER: 0})
            affected = {j//local_n for j in changes}
            hot = baseline
            for i in affected:
                ref = ones if i < first else (zeros if i > first else ones[:cut]+zeros[cut:])
                edited = tuple(changes.get(i*local_n+j, x) for j, x in enumerate(ref))
                hot += excess(edited)-excess(ref)
            cold = (copies-1)*e0 + excess(protected(zeros, b))
            assert -3*(len(SIBLINGS)+2+budget) <= hot <= 2+3*(len(SIBLINGS)+2+budget)
            assert k_hi*abs(hot) <= n//2 and k_lo*cold <= -6*n
            trials += 1
    return n, budget, trials


def equal_margin_controls():
    """Positive/negative literal switches with all row and owner raw counts held fixed."""
    count = 4
    names = []
    rows = []
    for i in range(count):
        a, b, c, d, e = range(5*i+1, 5*i+6)
        rows.extend(((-a, b, c), (a, -b, d), (c, 5*((i+1) % count)+4, e)))
        names.extend([abs(lit) for row in rows[-3:] for lit in row])
    cold = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    hot = (0, 1, 0, 1, 0, 0, 0, 0, 1)

    def describe(word):
        row_sums = tuple(sum(word[j:j+3]) for j in range(0, len(word), 3))
        total = [0]*(5*count+1)
        ones = total.copy()
        for site, x in zip(names, word):
            total[site] += 1
            ones[site] += x
        failed = sum(not any(word[3*j+k] == (lit > 0) for k, lit in enumerate(row))
                     for j, row in enumerate(rows))
        return row_sums, ones, sum(word)-failed-sum(min(n, d-n) for n, d in zip(ones, total))

    checks = 0
    for bit in BITS:
        target = (bit,) + hot[1:]
        base = target + cold*(count-1)
        fixed_rows, fixed_owners, cold_e = describe(base)
        assert cold_e == 2-count+2*bit
        for touched in range(count//2+1):
            for reads in combinations(range(1, len(base)), touched):
                blocks = {j//9 for j in reads}
                other = target + sum((cold if i in blocks else hot for i in range(1, count)), ())
                row_sums, owners, e = describe(other)
                assert all(base[i] == other[i] for i in reads)
                assert row_sums == fixed_rows and owners == fixed_owners
                assert e == count+2*bit-2*len(blocks-{0}) and e >= 0
                checks += 1
    return checks


def ideal_terms(tau, y, center, degree, lam, target_sign, helper_bit):
    # The designated helper literal is true for both values of the target.
    raw_ports = (y,) + (1,)*(degree-1)
    signed = (y ^ target_sign, helper_bit, 1-helper_bit)
    product_terms = [gate_sum(tau, signed, lam)]
    for port in raw_ports:
        product_terms.extend((gate_sum(tau, (1-center, port, port), lam),
                              gate_sum(tau, (center, 1-port, 1-port), lam)))
    return lam**((1-tau)*(center+y)) * prod(product_terms)


def native_star_controls():
    tests = 0
    for lam in (F(1, 32), F(1, 128), F(1, 512)):
        for d, sign, helper in product(range(2, 10), BITS, BITS):
            prob = []
            for tau in BITS:
                masses = [sum(ideal_terms(tau, y, x, d, lam, sign, helper) for x in BITS)
                          for y in BITS]
                prob.append(masses[1]/sum(masses))
            assert prob[0] <= 3*lam and prob[1] >= 1-5*lam
            tests += 1
    return tests


def literal_ring_check():
    """Sum all private gate choices on a two-port star with a real shifted bridge."""
    lam, rho = F(5118, 5120), F(W+2, W-1)
    tested = 0
    for tau, sign in product(BITS, repeat=2):
        measured = [0, 0]
        expected = [0, 0]
        for y, x in product(BITS, repeat=2):
            gates = [(y ^ sign, 1), (1-x, y), (x, 1-y), (1-x, 1), (x, 0)]
            for aux in product(BITS, repeat=len(gates)):
                rows = tuple(int(tau or not z) for z in (x, y))
                rows += tuple(c for g, (first, tail) in zip(aux, gates)
                              for c in packet(tau, g, first, tail))
                measured[y] += trace_chain([mul(inside(rows), bridge(1)),
                                            mul(inside((tau,), True), bridge(1, 1))])
                tested += 1
            expected[y] += ideal_terms(tau, y, x, 2, lam, sign, 1)
        mismatch = F(measured[0], measured[1]) / (expected[0]/expected[1])
        assert rho**-54 <= mismatch <= rho**54
    return tested


if __name__ == "__main__":
    sets = all_small_query_sets()
    n, budget, trials = calibrated_large_control()
    print(f"{sets} exhaustive agreement sets; {n} selectors in the repeated proper YES example, "
          f"protecting {budget} extra reads in {trials} calibrated endpoint comparisons.")
    print(f"{equal_margin_controls()} equal row/star count query comparisons.")
    print(f"{native_star_controls()} isolated near-extremal star comparisons, "
          f"{literal_ring_check()} microscopic private words on the shifted ring.")
