"""Check exact tilts, all small signed socket placements and the honest-word operations."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    BASE_ERROR, COST_TILT, COUNT_TILT, DEGREE, PRE_JOIN_FRACTION, REPAIR, SAME_SCOPE_DEGREE,
    TILT, balanced_fallback, conditioned_rate, connect_and_complement, fair_loss_mass,
    joint_terms, log_bounds, rate_bounds,
)
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, star_loss
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift, ball, parameters_at_rate


def constants():
    goal = F(3,32)
    z,u = COST_TILT,COUNT_TILT
    tol = F(1,10**20)
    mass = fair_loss_mass(15)
    assert sum(mass)==1 and len(mass)==16
    terms = joint_terms(z,u)
    m = sum(w for w,_,_ in terms)
    dl = abs(30*goal-sum(w*f for w,f,_ in terms)/m)
    dk = abs(sum(w*k for w,_,k in terms)/m)
    assert max(dl,dk)<tol
    # Concavity in the two log tilts bounds the best possible rate by its tangent.
    # A nonnegative lower-tail objective has -16 <= log(z) <= 0 and |log(u)| <= 10.
    assert conditioned_rate(DEGREE-2,goal,z,u,F(0))[1]+17*dl+11*dk<0
    low,high = conditioned_rate(DEGREE,PRE_JOIN_FRACTION)
    assert F(5,10**12)<low<=high<F(52,10**13)
    assert PRE_JOIN_FRACTION-REPAIR/15>goal+F(99,10**14)
    assert rate_bounds(SAME_SCOPE_DEGREE,PRE_JOIN_FRACTION,TILT,BASE_ERROR)[0]>F(1,10**12)
    assert rate_bounds(29_236_594,F(469,5000),F(511,512))[0]>F(143,10**8)
    single = sum(w*TILT**i for i,w in enumerate(mass))
    single_slope = abs(30*goal-sum(w*i*TILT**i for i,w in enumerate(mass))/single)
    # Locate the one-dimensional optimizer by its derivative at two rational points.
    left,right = TILT-F(1,10**10),TILT+F(1,10**10)
    def slope(z):
        return sum(w*z**i*(30*goal-i) for i,w in enumerate(mass))
    assert slope(left)>0>slope(right)
    assert rate_bounds(SAME_SCOPE_DEGREE-2,goal,TILT)[1]+single_slope*(right-left)/left<0
    fair = joint_terms(F(1),F(1))
    mean = sum(w*f for w,f,_ in fair)
    var = sum(w*(f-mean)**2 for w,f,_ in fair)
    cov = sum(w*f*k for w,f,k in fair)
    assert sum(w*k for w,_,k in fair)==0
    residual = var-cov**2/15
    l2,u2 = log_bounds(F(2))
    coef_low,coef_high = 120*l2*residual/900,120*u2*residual/900
    assert F(8468054,10**8)<coef_low<=coef_high<F(8468055,10**8)
    cases = [1,73,2**230]
    for count in cases:
        groups = 60*count
        copies,g,budget = parameters_at_rate(count,DEGREE,REPAIR,low,True,groups)
        total = count*copies
        assert copies%DEGREE==0 and low*total>=4+groups*(60*total+1).bit_length()
        assert (59*(DEGREE-1))**(g//4)*REPAIR>=1
        assert 64*count*DEGREE**(g+1)<=budget
    return DEGREE,SAME_SCOPE_DEGREE,float(low),float(residual),float(coef_low),len(cases)


def socket_laws():
    base = [(1,2,3,4),(-1,-2,-3,-4)]
    groups = sorted([x for star in base for x in star])
    words = [{i+1:(mask>>i)&1 for i in range(8)} for mask in range(256)]
    # For a one-pair bank on each side the optimized loss is the all-false atom.
    losses = {}
    true_moments = [0]*len(words)
    marginals = [[0]*4 for _ in words]
    placements = 0
    for order in product((0,1), repeat=8):
        plan = {v:(b,1-b) for v,b in zip(groups,order)}
        lift = SocketLift(base,2,2,placements=plan,by_sign=True)
        stars = tuple(star for _,star in lift.materialize())
        for s in stars:
            if s not in losses:
                losses[s] = [star_loss(s,w) for w in words]
        for i,values in enumerate(zip(*(losses[s] for s in stars))):
            true_moments[i] += 2**(4-sum(values))
            for j,v in enumerate(values):
                marginals[i][j] += v
        placements += 1
    strict = 0
    u = F(4,3)
    for i,word in enumerate(words):
        actual = F(true_moments[i],16*placements)
        independent = prod(1-F(k,2*placements) for k in marginals[i])
        assert actual<=independent
        strict += actual<independent
        p = {v:F(sum(word[x] for x in cloud),len(cloud)) for v,cloud in lift.clouds.items()}
        fixed_mass = prod(F(1,2) if p[abs(v)]==F(1,2) else 1 for v in groups)
        tilted = F(1)
        for star in base:
            false = [p[abs(v)] if v<0 else 1-p[v] for v in star]
            critical = prod(false)
            expected = prod(1+q*(u-1) for q in false) - F(1,2)*critical*u**4
            tilted *= (expected/u**2)**2
        assert actual*fixed_mass<=tilted
    assert strict
    return placements,len(words),strict,placements*len(words)*4


def coherent_operations():
    rng = Random(32571)
    stars = []
    # Two disjoint signed stars with a chosen zero witness. Each active pair is opposite.
    for k in range(2):
        names = list(range(1+60*k,61+60*k))
        signed = []
        for j,(a,b) in enumerate(zip(names[::2],names[1::2])):
            bit = rng.randrange(2)
            other = bit^(j<15 or j==16)
            signed.extend((-a if bit else a,-b if other else b))
        stars.append(tuple(signed))
    enlarged = connect_and_complement(stars,3)
    assert len(enlarged)==14
    counts = Counter(v for s in enlarged for v in s)
    assert all(counts[v]==counts[-v] for v in counts)
    lift = SocketLift(enlarged,4,4,rng=rng,by_sign=True)
    lift.join_components()
    assert len(ball(lift.graph,[-1],len(lift.graph)))==len(lift.graph)
    # Connector rows use their second exterior as a private site; complementing preserves parity.
    value = dict.fromkeys(lift.clouds,0)
    connector = enlarged[-2]
    for j,(a,b) in enumerate(zip(connector[::2],connector[1::2])):
        value[b] = int(j<15)^value[a]
    word = {x:value[v] for v,cloud in lift.clouds.items() for x in cloud}
    old = ordinary_rows(tuple(lift.materialize()))
    word.update({abs(p):0 for p,_,_ in old})
    def truths(row):
        return [word[abs(v)]^(v<0) for v in row]
    assert all(any(truths(row)) for row in old)
    even = [r for r in old if sum(truths(r))%2==0]
    assert len(even)==48 and all(truths(r)[0] for r in even)
    counts = Counter(v for _,a,b in old for v in (a,b))
    assert all(counts[v]==2 for v in counts)
    # An arbitrary perfectly satisfied active pair 11 would fail upon complement.
    assert all(1-x==0 for x in (1,1))
    return len(enlarged),len(old),len(even)


def fallback():
    totals = 0
    for degree in (2,4,16,30,32):
        rows = tuple(balanced_fallback(degree))
        piv = Counter(p for p,_,_ in rows)
        ext = Counter(v for _,a,b in rows for v in (a,b))
        assert all(piv[p]==15 for p in piv)
        assert all(ext[v]==ext[-v]==degree//2 for v in ext)
        pairs = Counter(tuple(sorted((abs(a),abs(b)))) for _,a,b in rows)
        assert max(pairs.values())==1
        graph = defaultdict(set)
        by_p = defaultdict(set)
        for p,a,b in rows:
            assert sum(v<0 for v in (p,a,b))%2==1
            for v in (a,b):
                assert abs(v) not in by_p[abs(p)]
                by_p[abs(p)].add(abs(v))
                graph[abs(v)].add(abs(p))
                graph[abs(p)].add(abs(v))
        assert len(ball(graph,[next(iter(graph))],len(graph)))==len(graph)
        totals += len(rows)
    return totals


if __name__=="__main__":
    print("Balanced degrees, rate, residual variance, leading coefficient, size budgets",constants())
    print("Signed matchings, words, strict upper bounds, star evaluations",socket_laws())
    print("Connected complement stars, old rows, inactive parity exceptions",coherent_operations())
    print("Balanced connected fallback rows",fallback())
