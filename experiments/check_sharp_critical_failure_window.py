"""Check the two-component allocation, the geometric degree profile and its native scores."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb, erf, exp, fsum, lgamma, log, pi, prod, sqrt
from unittest.mock import patch

import thermal_failure_layer_cost as physical
from check_critical_failure_tilt import radial_degree_weights
from check_thermal_failure_layer_cost import DrawRecord, binomial, explicit_kernel
from critical_degree_full_failure_moment import (
    NativeCriticalFailureProposal, critical_contact, sharp_critical_mixture, smaller_saddle,
)
from spanning_tree_clause_selection import determinant


def allocation_controls():
    grids = 0
    for n in range(1, 7):
        for d in range(n+1):
            kernels = [explicit_kernel(n, d, j, 0) for j in range(n+1)]
            for q in (F(1, 64), F(1, 16)):
                target = binomial(n, q)
                main = physical.projected_product_counts(n, d, q)
                cost, center, share, law = sharp_critical_mixture(n, d, q)
                assert sum(law) == 1 and min(law) > 0
                assert cost == sum(a*a/b for a, b in zip(target, law))
                for j, kernel in enumerate(kernels):
                    for i in range(n+1):
                        expected = tuple((sum(column)/(n+1) + (n-i)*u + i*v)/(n+1)
                                         for column, u, v in zip(zip(*kernels), main, kernel))
                        assert cost <= sum(a*a/b for a, b in zip(target, expected))
                        if j == center and F(i, n) == share:
                            assert expected == law
                        grids += 1
    return grids


def degree_row(n, k, d):
    """Elementary symmetric polynomial values on count k, through degree d."""
    previous, current = 0, 1
    row = [current]
    for j in range(d):
        previous, current = current, ((n+6*j-8*k)*current-7*(n-j+1)*previous)//(j+1)
        row.append(current)
    return row


def two_region_determinants():
    checks = 0
    for n in range(2, 6):
        for d in range(n+1):
            masks = [a for a in range(1 << n) if a.bit_count() <= d]
            gram = [[8**(n-(a|b).bit_count()) for b in masks] for a in masks]
            normalizer = determinant(gram)
            for center in range(n+1):
                weights = [1 + 3*(k == center) + int(2*k >= n) for k in range(n+1)]
                entries = [sum(w*comb(n-i, k-i)*7**(n-k) for k, w in enumerate(weights)
                               if k >= i) for i in range(n+1)]
                full = F(determinant([[entries[(a|b).bit_count()] for b in masks]
                                      for a in masks]), normalizer)
                reduced = F(1)
                for h in range(min(n//2, d)+1):
                    m = n-2*h
                    ell = min(d-h, m)
                    rows = [degree_row(m, k, ell) for k in range(m+1)]
                    weighted = [weights[k+h]*comb(m,k)*7**(m-k) for k in range(m+1)]
                    matrix = [[sum(w*row[i]*row[j] for w, row in zip(weighted, rows))
                               for i in range(ell+1)] for j in range(ell+1)]
                    norms = prod(8**m*comb(m, i)*7**i for i in range(ell+1))
                    copies = comb(n, h)-(comb(n, h-1) if h else 0)
                    reduced *= F(determinant(matrix), norms)**copies
                assert full == reduced
                checks += 1
    return checks


def jacobi_controls():
    checks = 0
    for n in range(2, 14):
        weights = [radial_degree_weights(n, k) for k in range(n+1)]
        for j in range(n+1):
            # Apply the count operator to E_j in the unnormalized degree basis.
            state = {j: 1}
            for power in range(6):
                expected = sum(F(k, n)**power * weights[k][j] for k in range(n+1))
                assert expected == F(state.get(j, 0), (8*n)**power)
                nxt = {}
                for i, c in state.items():
                    for neighbor, value in ((i, (n+6*i)*c), (i+1, -(i+1)*c),
                                            (i-1, -7*(n-i+1)*c)):
                        if 0 <= neighbor <= n:
                            nxt[neighbor] = nxt.get(neighbor, 0)+value
                state = nxt
                checks += 1
    return checks


def log_binomial(n, k, p):
    return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1) + k*log(p)+(n-k)*log(1-p))


def projected_profile(n, k, d):
    row = degree_row(n, k, d)
    assert min(row) > 0
    amplitudes = [1.]
    for j in range(d, 0, -1):
        amplitudes.append(amplitudes[-1]*(row[j-1]/row[j])*sqrt(7*(n-j+1)/j))
    norm = fsum(x*x for x in amplitudes)
    log_capacity = (log_binomial(n, k, 1/8)+2*log(row[-1])
                    -log(comb(n, d))-d*log(7)+log(norm))
    return log_capacity, [x/sqrt(norm) for x in amplitudes]


def warm_limits():
    p, q = 1/8, 1/16
    theta, r, slope = map(float, critical_contact(F(1, 8), F(1, 16), digits=58, steps=74))
    alpha = (1-p)/p
    b = 1-(1+alpha)*r-(1-alpha)*theta
    z = 2*theta/(b+sqrt(b*b-4*alpha*theta*(1-theta)))
    v = z*((1-r)/(1+z)**2-r*alpha/(1-alpha*z)**2)
    curvature = 1/(r*(1-r))-2/v*(z*(1+alpha)/((1+z)*(1-alpha*z)))**2
    t = -2*log(r*(1-q)/(q*(1-r)))
    lam = 2*log(1-q+q*exp(-t/2))-theta*slope
    contrast = exp(-slope-t-2*lam)
    kappa = (1-exp(-slope))*v*sqrt(2*pi/curvature/(r*(1-r)*theta*(1-theta)))
    predicted = kappa*erf(sqrt(curvature/2)/4)
    result = []
    for n in (1024, 4096, 16384, 65536):
        d, center = int(n*theta), round(n*r)
        cap, profile = projected_profile(n, center, d)
        paired_cap, _ = projected_profile(n-2, center-1, d-1)
        half = int(sqrt(n)/4)
        weights = []
        fidelities = []
        for k in range(center-half, center+half+1):
            shell, neighbor = projected_profile(n, k, d)
            weights.append(exp(2*log_binomial(n, k, q)-shell+slope*(d-theta*n)))
            fidelities.append(fsum(a*b for a,b in zip(profile, neighbor))**2)
        result.append((n, fsum(weights)/sqrt(n)/predicted, min(fidelities),
                       exp(paired_cap-cap)/contrast, profile[0]**2/(1-exp(-slope))))
    assert max(abs(v-1) for v in result[-1][1:]) < .015
    return kappa, result


def native():
    draws = 0
    for decorated in (False, True):
        for t in (F(1), F(1,2), F(1, 2**256)):
            proposal = NativeCriticalFailureProposal(5, 2, t, decorated, sharp=True)
            if t == 1:
                assert proposal.moment == 1 and proposal.contact is None
            record = DrawRecord(788+draws)
            with patch.object(physical, "weighted_index", record.weighted):
                for _ in range(4):
                    record.probability = F(1)
                    word = proposal.draw(record)
                    assert record.probability == proposal.score(word)
                    draws += 1
    return draws


def cold_constants():
    values = []
    with localcontext() as ctx:
        ctx.prec = 150
        p, alpha = D(1)/8, D(7)
        for decorated in (False, True):
            q, _ = physical.clause_law(F(1, 2**256), decorated)
            x, r, slope = critical_contact(F(1, 8), q, digits=150, steps=144)
            z = smaller_saddle(p, r, x)
            v = z*((1-r)/(1+z)**2-r*alpha/(1-alpha*z)**2)
            curvature = 1/(r*(1-r))-2/v*(z*(1+alpha)/((1+z)*(1-alpha*z)))**2
            scaled = (1-(-slope).exp())*v/(curvature*r*(1-r)*x*(1-x)).sqrt()
            values.append(float(scaled)*sqrt(2*pi))
    assert 5.315e-39 < values[0] < 5.316e-39 and 4.670e-39 < values[1] < 4.671e-39
    return values


if __name__ == "__main__":
    print("rational contact/weight allocations", allocation_controls(), flush=True)
    print("joint labeled shell and central-set determinants", two_region_determinants(), flush=True)
    print("literal spectral moments of the count recurrence", jacobi_controls(), flush=True)
    print("warm leading constant and normalized window, overlap, contrast, last-degree ratios",
          warm_limits(), flush=True)
    print("complete native draw and score controls", native(), flush=True)
    print("numerical leading constants at the two native parameters", cold_constants(), flush=True)
