"""Rebuild the degree-thirty price proof and check it by counting binomial tails."""

import argparse
from fractions import Fraction
from itertools import product
from math import comb
import re

from checked_lean_closure import checked_lean


DENOM = 288230376151711744
SLOPE = 131601328998721864
COST = 5834344442811821
ETA = Fraction(1, 2**25)


def tail_price(a, b, p, q):
    def tails(count, hit):
        mass = [comb(count, i) * hit**i * (1-hit)**(count-i) for i in range(count+1)]
        return [sum(mass[i:]) for i in range(1, count+1)]

    return sum(x*y for x, y in zip(tails(a, p), tails(b, q))) / (a+b)


def coefficient_check():
    raw = []
    for k in range(31):
        raw.append(sum(min(i, k-i) * comb(15, i) * comb(15, k-i)
                       for i in range(max(0, k-15), min(15, k)+1)))
    residual = [DENOM*v + 30*COST*comb(30, k) -
                (30*SLOPE*comb(29, k-1) if k else 0)
                for k, v in enumerate(raw)]
    # Divide starting at the opposite (pure hit) end from Lean.
    quotient = [0] * 29
    for k in reversed(range(29)):
        step = residual[k+2]
        q, r = divmod(step, 9)
        assert r == 0 and q > 0
        quotient[k] = q
        residual[k] -= q
        residual[k+1] += 6*q
        residual[k+2] -= 9*q
    assert not any(residual)
    return len(quotient), min(quotient)


def literal_profiles():
    tests = 0
    for n in range(1, 6):
        for x, y, u, v in ((1, 3, 2, 2), (2, 1, 1, 2), (0, 1, 3, 0), (4, 1, 3, 2)):
            brute = 0
            for mask in range(1 << (2*n)):
                a = (mask & ((1 << n)-1)).bit_count()
                b = (mask >> n).bit_count()
                brute += min(a, b)*x**a*y**(n-a)*u**b*v**(n-b)
                tests += 1
            value = Fraction(brute, 2*n*(x+y)**n*(u+v)**n)
            assert value == tail_price(n, n, Fraction(x, x+y), Fraction(u, u+v))
    return tests


def bank_checks():
    rates = [Fraction(x, 16) for x in range(17)]
    prices = {(a, b): tail_price(15, 15, a, b) for a, b in product(rates, repeat=2)}
    comparisons = 0
    for low, a, b in product(rates, repeat=3):
        if low <= min(a, b):
            assert prices[a, b] >= prices[low, low] >= (SLOPE*low-COST)/DENOM
            comparisons += 1
    assert prices[Fraction(1, 4), Fraction(1, 4)] == Fraction(27065987806868645, DENOM)
    # In the unequal-count example the fair price exceeds the midpoint of two genuine banks.
    quarter = tail_price(2, 10, Fraction(1, 4), Fraction(1, 4))
    midpoint = sum(tail_price(2, 10, p, p) for p in (Fraction(1,8), Fraction(3,8))) / 2
    assert quarter-midpoint == Fraction(109241795, 412316860416)
    return comparisons


def threshold():
    p = Fraction(1, 4) - 72*ETA
    lower = (SLOPE*p-COST)/DENOM
    exact = tail_price(15, 15, p, p)
    assert lower == Fraction(14190224563792424587663, 151115727451828646838272)
    def final(q, k):
        return (q - Fraction(59, 4*(k-1))) / (1+ETA)
    cutoff = Fraction(3, 32)
    assert final(exact, 96389) < cutoff < final(lower, 96390)
    assert final(lower, 100000) > cutoff + Fraction(55249, 10**10)
    return final(lower, 96390)-cutoff, final(exact, 96389)-cutoff


def verify(executable):
    names = ("price_diagonal", "diagonal_support", "heterogeneous_price", "bank_support",
             "mixture_support", "before_distinct_indices", "strict_printed_margin",
             "size_cutoff", "printed_degree_thirty", "printed_at_larger_bank",
             "preceding_budget_permits_cutoff")
    with checked_lean(executable, "BalancedStarBanks") as (version, modules, query):
        result = query("import BalancedStarBanks\n" +
                       "".join(f"#print axioms BalancedStar.{name}\n" for name in names))
        reports = re.findall(r"'BalancedStar\.([^']+)' (?:does not depend on any axioms|"
                             r"depends on axioms:\s*\[([^]]*)\])", result)
        assert tuple(name for name, _ in reports) == names
        for _, axioms in reports:
            assert {s.strip() for s in axioms.split(",") if s} <= {
                "propext", "Classical.choice", "Quot.sound"}
        print(version, modules, "kernel-checked modules")
        print(result.rstrip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Executable for the pinned Lean 4.19.0 release.")
    args = parser.parse_args()
    print("Positive quotient coefficients and smallest coefficient", coefficient_check())
    print("Literal trial words and heterogeneous comparisons", literal_profiles(), bank_checks())
    certified, preceding = threshold()
    print(f"Cutoff margins at 96390 (certificate) and 96389 (exact control): "
          f"{float(certified):.12g}, {float(preceding):.12g}", flush=True)
    verify(args.lean)
