"""Exact reduced isolated weights and finite parameter checks for raw-word search."""

from fractions import Fraction as F
from itertools import product
from math import log, prod

from sampler_local_views import mgg_edges


BITS = (0, 1)


def gate_violations(selector, literals, gate):
    a, b, c = literals
    observed = (selector, 1-a, gate)
    wrong_rows = sum(observed == (x, y, 1-x*y) for x, y in product(BITS, repeat=2))
    return wrong_rows + int(gate and not (b or c))


def gate_sum(selector, literals, lam):
    a, b, c = literals
    if b or c:
        return 1+lam
    if selector and not a:
        return 2*lam
    return 1+lam**2


def gate_control(lam):
    checks = 0
    for raw, signs, selector in product(product(BITS, repeat=3), product(BITS, repeat=3), BITS):
        literals = tuple(x^s for x, s in zip(raw, signs))
        direct = sum(lam**gate_violations(selector, literals, bit) for bit in BITS)
        assert direct == gate_sum(selector, literals, lam) <= 1+lam
        checks += 1
    return checks


def isolated(clauses, lam, coupling=2):
    # One raw bit, two clause selectors, one spare; every selector has a reward.
    n, m, total = 1, len(clauses), 4
    assert n+m <= total
    edges = mgg_edges(2)
    weights = {}
    bad = {}
    for x in BITS:
        literals = [tuple(x if lit > 0 else 1-x for lit in row) for row in clauses]
        failures = sum(not any(row) for row in literals)
        bad[x] = failures > 0
        full = F(0)
        for tau in product(BITS, repeat=total):
            cuts = sum(tau[i] != tau[j] for i, j in edges)
            base = (1-tau[0])*x+coupling*cuts
            # Histogram all private-gate and reward assignments independently of the formula below.
            hist = {}
            for gates in product(BITS, repeat=m):
                work = base+sum(gate_violations(tau[n+i], row, g)
                                for i, (row, g) in enumerate(zip(literals, gates)))
                for rewards in product(BITS, repeat=total):
                    loss = work+sum(y*(1-s) for y, s in zip(rewards, tau))
                    hist[loss] = hist.get(loss, 0)+1
            exact = sum(count*lam**loss for loss, count in hist.items())
            analytic = lam**base*prod(1+lam**(1-s) for s in tau)*prod(
                gate_sum(tau[n+i], row, lam) for i, row in enumerate(literals))
            assert exact == analytic
            if all(tau):
                assert exact <= 2**total*(1+lam)**m*(2*lam/(1+lam))**failures
                if failures == 0:
                    assert hist[0] == 2**total and exact >= 2**total
            if not any(tau):
                assert exact <= lam**x*(1+lam)**(total+m)
                if x == 0:
                    assert hist[0] == 1 and exact >= 1
            full += exact
        weights[x] = full
    return weights, bad


def exponent_budgets():
    # From 4 lambda^(gamma/16) <= 1/16 one has lambda^(gamma/32) <= 1/8.
    delta = 8
    lam = F(1, 200*delta**2)
    zeta = F(1, 100*delta**2)
    common = F(101, 100)*(1+zeta)
    assert common*(1+lam)**2/2 <= F(52, 100)
    assert common*2*F(1, 8) <= F(26, 100)
    # Both ratios decrease in N. Test at the guaranteed minimum.
    n = 16
    assert (F(52, 55))**n+(F(26, 55))**n < 1
    # A rational instance of the tunable slope sandwich: let u <= 1001/1000.
    # As above these two endpoint checks extend to every N >= 16 by monotonicity.
    u = F(1001, 1000)
    lower_base, upper_base = F(199, 100), F(201, 100)
    assert (lower_base*u/2)**n+(lower_base/4)**n < 1
    assert (2*u/upper_base)**n+(u/upper_base)**n < 1


def main():
    # The one-bit YES forces x=1, and each NO word fails exactly one of two clauses.
    yes = ((1, 1, 1), (1, 1, 1))
    no = ((1, 1, 1), (-1, -1, -1))
    total = 4
    checks = 0
    for lam in (F(1, 16), F(1, 256), F(1, 2**192)):
        checks += gate_control(lam)
        wy, bad_y = isolated(yes, lam)
        wn, bad_n = isolated(no, lam)
        assert bad_y == {0: True, 1: False} and all(bad_n.values())
        assert wy[1] == max(wy.values()) and wn[0] == max(wn.values())
        assert wy[1] >= 2**total and 1 <= wn[0] < wy[1]
        best_ratio = wy[1]/wn[0]
        repair_ratio = wy[1]/wy[0]
        if lam <= F(1, 2**192):
            unnormalized_budget = F(55, 100)**total*2**total
            assert wy[0] < unnormalized_budget and sum(wn.values()) < unnormalized_budget
            assert wy[0]/sum(wy.values()) < F(55, 100)**total
            for ratio in (best_ratio, repair_ratio):
                assert F(1999, 1000)**total < ratio < F(2001, 1000)**total
        print(f"lambda=2^-{lam.denominator.bit_length()-1}: "
              f"log(YES best/NO best)/N={log(float(best_ratio))/total:.9f}, "
              f"log(YES best/YES zero)/N={log(float(repair_ratio))/total:.9f}.")
    exponent_budgets()
    print(f"{checks} signed gate comparisons; 2,048 complete Boolean words per formula per lambda; "
          "original exponent bounds and rational 1.99/2.01 slope sandwich passed.")


if __name__ == "__main__":
    main()
