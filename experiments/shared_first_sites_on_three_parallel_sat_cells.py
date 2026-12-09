"""Exact conditional packing of three passing cost shells with actual shared first-shore sites."""

from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import comb


@cache
def conditional_shells(h0, h1, shared0, shared1, p):
    if not (0 <= shared0 <= h0 <= 15 and 0 <= shared1 <= h1 <= 15 and p in (0, 1)):
        raise ValueError("shared counts and parity must fit the two fifteen-site banks")
    counts = [0]*16
    for i in range(16-h0):
        for j in range(16-h1):
            if (i+j+shared0+shared1) % 2 == p:
                counts[min(i+shared0,j+shared1)] += comb(15-h0,i)*comb(15-h1,j)
    return tuple(counts)


GOOD = tuple(triple for triple in combinations_with_replacement(range(16),3) if sum(triple) <= 18)


@cache
def incidence():
    return tuple(tuple(triple.count(z) for z in range(16)) for triple in GOOD)


def exact_packing(counts):
    """A solver-independent certificate is verified even when a floating basis is unavailable."""
    import z3

    y = [z3.Real(f"price_{z}") for z in range(16)]
    upper = z3.Optimize()
    upper.add(*(a >= 0 for a in y), *(z3.Sum([y[i] for i in t]) >= 1 for t in GOOD))
    value = upper.minimize(3*z3.Sum([n*v for n,v in zip(counts,y,strict=True) if n]))
    if upper.check() != z3.sat:
        raise ArithmeticError("conditional shell price should be finite")
    model = upper.model()
    prices = tuple(model.eval(v,model_completion=True).as_fraction() for v in y)
    optimum = Fraction(str(value.lower()))
    tight = [t for t in GOOD if all(counts[z] for z in t) and sum(prices[z] for z in t) == 1]
    weights = {t:z3.Real("mass_" + "_".join(map(str,t))) for t in tight}
    lower = z3.SolverFor("QF_LRA")
    lower.add(*(x >= 0 for x in weights.values()))
    lower.add(z3.Sum(list(weights.values())) == z3.Q(optimum.numerator,optimum.denominator))
    for z in range(16):
        lower.add(z3.Sum([t.count(z)*w for t,w in weights.items() if z in t]) <= 3*counts[z])
    if lower.check() != z3.sat:
        raise ArithmeticError("no rational primal matched the optimum")
    model = lower.model()
    used = {t:model.eval(v,model_completion=True).as_fraction() for t,v in weights.items()}
    used = {t:v for t,v in used.items() if v}
    return verify_packing(counts,prices,used),prices,used


@cache
def solve_packing(counts):
    if min(counts) < 0 or not any(counts):
        raise ValueError("the conditional shell law must have positive total mass")
    if not any(counts[7:]):
        used = {(z,z,z):Fraction(c) for z,c in enumerate(counts) if c}
        prices = (Fraction(1,3),)*16
        return verify_packing(counts,prices,used),prices,used
    if not any(counts[:7]):
        prices = (1,)*7+(0,)*9
        return verify_packing(counts,prices,{}),prices,{}
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError:
        return exact_packing(counts)

    mat = np.array(incidence(), dtype=int)
    result = linprog(3*np.array(counts), A_ub=-mat, b_ub=-np.ones(len(mat)), bounds=(0,None),
                     method="highs-ds", options={"dual_feasibility_tolerance": 1e-9,
                                                 "primal_feasibility_tolerance": 1e-9})
    if not result.success:
        return exact_packing(counts)
    prices = tuple(Fraction(float(x)).limit_denominator(100000) for x in result.x)
    used = {t: Fraction(float(-v)).limit_denominator(1000) for t,v in zip(GOOD, result.ineqlin.marginals,
                                                                            strict=True) if v < -1e-8}
    try:
        value = verify_packing(counts, prices, used)
    except ValueError:
        return exact_packing(counts)
    return value, prices, used


def verify_packing(counts, prices, used):
    if len(counts) != 16 or len(prices) != 16 or min(counts) < 0 or min(prices) < 0:
        raise ValueError("the conditional shell law and prices need sixteen nonnegative entries")
    if any(sum(prices[z] for z in t) < 1 for t in GOOD):
        raise ValueError("some strictly passing shell triple has price below one")
    consumed = [Fraction() for _ in counts]
    for t, mass in used.items():
        if t not in GOOD or mass <= 0:
            raise ValueError("a packed triple is forbidden or has nonpositive mass")
        for z in t:
            consumed[z] += mass
    if any(x > 3*w for x,w in zip(consumed, counts, strict=True)):
        raise ValueError("the proposed triple packing overruns a shell marginal")
    upper = 3*sum(c*y for c,y in zip(counts, prices, strict=True))
    if sum(used.values()) != upper:
        raise ValueError("the proposed rational primal and dual prices differ")
    return upper


def optimum(h0, h1, p, solve=solve_packing):
    total = Fraction()
    for a in range(h0+1):
        for b in range(h1+1):
            counts = conditional_shells(h0,h1,a,b,p)
            if any(counts):
                value, _, _ = solve(counts)
                total += comb(h0,a)*comb(h1,b)*value
    return total / 2**29
