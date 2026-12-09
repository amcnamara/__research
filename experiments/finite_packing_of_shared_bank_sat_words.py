"""Exact passing masses for repeated signed SAT cells with one common named bank."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, lcm

from shared_first_sites_on_three_parallel_sat_cells import conditional_shells
from stratifying_uniform_parity_words_on_parallel_sat_stars import maximum_limiting_passage


def budget(cells):
    if cells < 1:
        raise ValueError("at least one SAT cell is required")
    return (99*cells-1)//16


def cheapest_patterns(prices, support, cells):
    """One cheapest supported path for each reachable accepted terminal sum."""
    return cheapest_typed_patterns(prices,(support,)*cells,budget(cells))


def cheapest_typed_patterns(prices, layers, cap):
    """A price index encodes a marginal type and a shell as 16*type + shell."""
    scale = lcm(*(Fraction(v).denominator for v in prices))
    price = [int(scale*v) for v in prices]
    previous = {0:0}
    parents = []
    for support in layers:
        stage,back = {},{}
        for old,amount in previous.items():
            for z in support:
                total = old+z%16
                candidate = amount+price[z]
                if total <= cap and (total not in stage or candidate < stage[total]):
                    stage[total],back[total] = candidate,z
        previous = stage
        parents.append(back)
    result = []
    for total,amount in previous.items():
        path = []
        for back in reversed(parents):
            z = back[total]
            path.append(z)
            total -= z%16
        result.append((Fraction(amount,scale),tuple(sorted(path))))
    return result


def verify(counts, cells, prices, used):
    if (len(counts) != 16 or len(prices) != 16 or min(counts) < 0 or min(prices) < 0
            or not any(counts)):
        raise ValueError("invalid conditional shell data")
    support = [z for z,w in enumerate(counts) if w]
    if any(v < 1 for v,_ in cheapest_patterns(prices,support,cells)):
        raise ValueError("underpriced passing shell path")
    consume = [Fraction() for _ in counts]
    for pattern,weight in used.items():
        if (len(pattern) != cells or sum(pattern) > budget(cells) or weight <= 0
                or any(z not in support for z in pattern)):
            raise ValueError("illegal packed shell path")
        for z,m in Counter(pattern).items():
            consume[z] += m*weight
    if any(v > cells*w for v,w in zip(consume,counts,strict=True)):
        raise ValueError("overspent marginal")
    value = cells*sum(w*y for w,y in zip(counts,prices,strict=True))
    if value != sum(used.values()):
        raise ValueError("primal and dual totals disagree")
    return value,tuple(prices),used


def restricted(counts,cells,patterns,exact,*,rewards=None):
    support = [z for z,w in enumerate(counts) if w]
    rows = [Counter(t) for t in patterns]
    if rewards is None:
        rewards = [1]*len(patterns)
    if len(rewards)!=len(patterns):
        raise ValueError("each proposed path needs one reward")
    if not exact:
        try:
            from scipy.optimize import linprog
        except ImportError:
            return restricted(counts,cells,patterns,True,rewards=rewards)
        matrix = [[-row[z] for z in support] for row in rows]
        result = linprog([cells*counts[z] for z in support],A_ub=matrix,b_ub=[-h for h in rewards],
                         bounds=(0,None),method="highs-ds")
        if not result.success:
            return restricted(counts,cells,patterns,True,rewards=rewards)
        prices = [Fraction() for _ in counts]
        for z,v in zip(support,result.x,strict=True):
            prices[z] = Fraction(float(v)).limit_denominator(100000)
        used = {t:Fraction(float(-v)).limit_denominator(1000000)
                for t,v in zip(patterns,result.ineqlin.marginals,strict=True) if v < -1e-8}
        return prices,used

    import z3
    y = {z:z3.Real(f"price_{z}") for z in support}
    opt = z3.Optimize()
    opt.add(*(v>=0 for v in y.values()))
    opt.add(*(z3.Sum([m*y[z] for z,m in row.items()])>=h for row,h in zip(rows,rewards,strict=True)))
    handle = opt.minimize(cells*z3.Sum([counts[z]*v for z,v in y.items()]))
    if opt.check() != z3.sat:
        raise ArithmeticError("restricted dual unavailable")
    price = [Fraction() for _ in counts]
    for z,v in y.items():
        price[z] = Fraction(str(opt.model().eval(v,model_completion=True)))
    value = Fraction(str(handle.lower()))
    weights = {t:z3.Real(f"mass_{i}") for i,(t,h) in enumerate(zip(patterns,rewards,strict=True))
               if sum(price[z] for z in t)==h}
    sat = z3.SolverFor("QF_LRA")
    reward = dict(zip(patterns,rewards,strict=True))
    sat.add(*(w>=0 for w in weights.values()),
            z3.Sum([reward[t]*w for t,w in weights.items()])==z3.Q(value.numerator,value.denominator))
    sat.add(*(z3.Sum([t.count(z)*w for t,w in weights.items() if z in t]) <= cells*counts[z] for z in support))
    if sat.check() != z3.sat:
        raise ArithmeticError("no rational primal at the restricted dual value")
    model = sat.model()
    used = {t:Fraction(str(model.eval(w,model_completion=True))) for t,w in weights.items()}
    return price,{t:w for t,w in used.items() if w}


@cache
def finite_packing(counts,cells,force_exact=False):
    support = [z for z,w in enumerate(counts) if w]
    cap = budget(cells)
    if not support:
        raise ValueError("the prescribed shared pattern is impossible")
    if cells*max(support) <= cap:
        return verify(counts,cells,(Fraction(1,cells),)*16,
                      {(z,)*cells:Fraction(counts[z]) for z in support})
    if cells*min(support) > cap:
        return verify(counts,cells,(0,)*16,{})
    patterns = {(z,)*cells for z in support if cells*z <= cap}
    exact = force_exact
    while True:
        prices,used = restricted(counts,cells,sorted(patterns),exact)
        under = {t for v,t in cheapest_patterns(prices,support,cells) if v<1}
        fresh = under-patterns
        if fresh:
            patterns.update(fresh)
            continue
        try:
            return verify(counts,cells,prices,used)
        except ValueError:
            if exact:
                raise
            exact = True


def average(h0,h1,p,condition):
    total = Fraction()
    for a in range(h0+1):
        for b in range(h1+1):
            counts = conditional_shells(h0,h1,a,b,p)
            if any(counts):
                total += comb(h0,a)*comb(h1,b)*condition(counts)
    return total/2**29


def finite(h0,h1,p,cells):
    return average(h0,h1,p,lambda counts:finite_packing(counts,cells)[0])


def limiting(h0,h1,p):
    return average(h0,h1,p,lambda counts: maximum_limiting_passage(counts,Fraction(99,16)))
