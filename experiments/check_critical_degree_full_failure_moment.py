"""Rational layer capacities, steepest-descent controls and complete native scores."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, exp, log, pi, sqrt
from unittest.mock import patch

import thermal_failure_layer_cost as physical
from check_critical_failure_tilt import radial_degree_weights
from check_thermal_failure_layer_cost import DrawRecord, binomial, check_labeled_optimum, explicit_kernel
from critical_degree_full_failure_moment import (
    NativeCriticalFailureProposal, critical_contact, critical_mixture, decimal_fraction,
    eta, relative_entropy, shell_exponent, smaller_saddle,
)
from failure_layer_polynomial_kernels import layer_optima
from polynomial_tilts_for_independent_clauses import amplitude
from thermal_failure_layer_cost import projected_product_counts


def finite_mixtures():
    checks = pencils = 0
    for n in range(1, 7):
        for d in range(n+1):
            optima = layer_optima(n, d)
            for k, (cap, _) in enumerate(optima):
                check_labeled_optimum(n, d, k, cap)
                pencils += 1
            reserve = [sum(explicit_kernel(n, d, j, 0)[k] for j in range(n+1))/(n+1) for k in range(n+1)]
            orthogonal = [radial_degree_weights(n, k)[d] for k in range(n+1)]
            assert sum(orthogonal) == 1
            for q in (F(1, 64), F(1, 16), F(1, 9)):
                cost, share, counts = critical_mixture(n, d, q)
                primary = projected_product_counts(n, d, q)
                assert counts == tuple((1-share)*u+share*(v+w)/2 for u, v, w in zip(primary, reserve, orthogonal))
                target = binomial(n, q)
                assert min(counts) > 0 and sum(counts) == 1
                assert cost == sum(a*a/b for a, b in zip(target, counts))
                assert cost >= max(1, sum(a*a/b[0] for a, b in zip(target, optima)))
                for j in range(n+1):
                    beta = F(1, 1 << j)
                    competitor = [(1-beta)*u+beta*(v+w)/2 for u, v, w in zip(primary, reserve, orthogonal)]
                    assert cost <= sum(a*a/b for a, b in zip(target, competitor))
                checks += 1
    return checks, pencils


def saddle_controls():
    checked = 0
    for p, r, z in product((F(1, 8), F(1, 3), F(2, 3)),
                           (F(1, 1000), F(1, 100), F(1, 16)), (F(1, 256), F(1, 64), F(1, 16))):
        alpha = (1-p)/p
        degree = (1-r)*z/(1+z)-r*alpha*z/(1-alpha*z)
        variance = z*((1-r)/(1+z)**2-r*alpha/(1-alpha*z)**2)
        if degree <= 0 or variance <= 0:
            continue
        assert alpha*(1-degree)*z*z-(1-(1+alpha)*r-(1-alpha)*degree)*z+degree == 0
        assert z*z < degree/(alpha*(1-degree))
        for u in (F(1, 10), F(1, 4), F(1, 2), F(1)):
            shrink = 4*z*u/(1+z)**2
            growth = 4*alpha*z*u/(1-alpha*z)**2
            assert (1-r)*shrink-r*growth == 4*variance*u
        checked += 1
    return checked


def log_fraction(x):
    return log(x.numerator)-log(x.denominator)


def exact_top_weight(n, k, d):
    coefficient = amplitude(n, k, [0]*d+[1])
    return F(comb(n, k)*7**(n-k)*coefficient**2, 8**n*comb(n, d)*7**d)


def prefactors():
    with localcontext() as ctx:
        ctx.prec = 65
        p, r, delta = D(1)/8, D(1)/64, D(1)/32
        z = smaller_saddle(p, r, delta)
        v = z*((1-r)/(1+z)**2-r*7/(1-7*z)**2)
        leading = float((delta*(1-delta)/(r*(1-r))).sqrt()/v)/(2*pi)
        exponent = float(shell_exponent(p, r, delta))
        ratios = []
        for n in (256, 1024, 4096, 16384):
            w = exact_top_weight(n, n//64, n//32)
            ratios.append(exp(log_fraction(w)+log(n)-n*exponent)/leading)
        assert abs(ratios[-1]-1) < .003 and abs(ratios[0]-1) < .12
        return tuple(round(z, 7) for z in ratios)


def numerical_contacts():
    results = []
    with localcontext() as ctx:
        ctx.prec = 145
        p = D(1)/8
        cold = F(1, 2**256)
        qs = [F(1, 16), F(1, 64), *(physical.clause_law(cold, decorated)[0] for decorated in (False, True))]
        for rational_q in qs:
            delta, r, s = critical_contact(F(1, 8), rational_q, digits=145, steps=148)
            q = decimal_fraction(rational_q)
            assert eta(p, q) < delta < p and 0 < r < eta(p, delta) < q and s > 0
            assert abs(shell_exponent(p, r, delta)+2*relative_entropy(r, q)) < q*D('1e-25')
            z = smaller_saddle(p, r, delta)
            assert abs((1-r)*7*q*q*(1+z)**2/(r*(1-q)**2*(1-7*z)**2)-1) < D('1e-25')
            y = r*(1-q)/(q*(1-r))
            a, b2, e = 1-p+p*(-s).exp(), p*(1-p)*(1-(-s).exp())**2, p+(1-p)*(-s).exp()
            lam = (a+e*y*y+((a-e*y*y)**2+4*b2*y*y).sqrt())/2
            assert abs(2*(1-q+q*y).ln()-lam.ln()-s*delta) < q*D('1e-25')
            if q < D('1e-70'):
                assert abs(r/q-(D(2).sqrt()-1)) < D('1e-23')
            results.append((float(p-delta), float(r/q), float(s)))
    return results


def contact_shells():
    # A warmer control puts the contact at measurable counts. These are the
    # degree-basis shell ratios, independent of the exact finite mixture.
    q = F(1, 16)
    theta, contact, _ = critical_contact(F(1, 8), q, digits=56, steps=72)
    rows = []
    for n in (1024, 4096, 16384):
        d, middle = int(theta*n), int(contact*n)
        half = int(sqrt(n)/4)
        values = []
        for k in range(middle-half, middle+half+1):
            w = exact_top_weight(n, k, d)
            assert w
            target = comb(n, k)*q**k*(1-q)**(n-k)
            values.append(exp(2*log_fraction(target)-log_fraction(w)))
        rows.append((n, d, len(values), sum(values)/sqrt(n)))
    assert all(.001 < x[-1] < 100 for x in rows)
    return rows


def native():
    count = 0
    examples = []
    for decorated in (False, True):
        for n in (8, 9, 16):
            # The proved native bracket 1/8-4e-39 < theta < 1/8 fixes these floors.
            d = (n-1)//8
            proposal = NativeCriticalFailureProposal(n, d, F(1, 2**256), decorated)
            target = binomial(n, proposal.q)
            lower = max(F(1), sum(a*a/h[0] for a, h in zip(target, layer_optima(n, d))))
            assert lower <= proposal.moment
            if n == 16:
                examples.append((float(lower), float(proposal.moment)))
                assert F(2577, 1000) < lower <= proposal.moment < F(2578, 1000)
            record = DrawRecord(23092+count)
            with patch.object(physical, "weighted_index", record.weighted):
                for _ in range(4):
                    record.probability = F(1)
                    word = proposal.draw(record)
                    assert record.probability == proposal.score(word)
                    count += 1
    return count, examples


if __name__ == "__main__":
    print("finite critical mixtures and exact labeled pencils", finite_mixtures(), flush=True)
    print("exact small-saddle identities and normalized coefficient controls", saddle_controls(), prefactors(), flush=True)
    print("numerical (p-theta, r*/q, s*)", numerical_contacts(), flush=True)
    print("warmed central rare-shell sums divided by sqrt(n)", contact_shells(), flush=True)
    print("complete native atom scores and n=16 brackets", native(), flush=True)
