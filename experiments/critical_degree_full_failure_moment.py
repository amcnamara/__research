"""An exactly scored critical-window mixture and a high-precision saddle diagnostic."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb
from random import SystemRandom

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from failure_layer_polynomial_kernels import radialized_kernel
from parity_scores_at_five_row_junctions import thermal_table
from polynomial_tilts_for_independent_clauses import loss_weights
from thermal_failure_layer_cost import (
    best_dyadic_count_mixture, draw_native, projected_product_counts, radial_layer_reserve,
)


def critical_mixture(n, d, q):
    """Full moment, selected reserve share and exact failure-count law for p=1/8."""
    primary = projected_product_counts(n, d, q)
    weights = loss_weights(n, [0]*d+[1])
    total = sum(weights)
    top = [F(v, total) for v in weights]
    reserve = tuple((u+v)/2 for u, v in zip(top, radial_layer_reserve(n, d)))
    return best_dyadic_count_mixture(n, q, primary, reserve)


def sharp_critical_mixture(n, d, q):
    """Optimize the evaluation count and its grid weight against the projected target."""
    primary = projected_product_counts(n, d, q)
    q = F(q)
    target = tuple(comb(n, k)*q**k*(1-q)**(n-k) for k in range(n+1))
    kernels = [radialized_kernel(n, d, j, 0) for j in range(n+1)]
    reserve_share = F(1, n+1)
    reserve = tuple(reserve_share*sum(column)/(n+1) for column in zip(*kernels))
    best = None
    for center, kernel in enumerate(kernels):
        def evaluate(index):
            contact_share = F(index, n)
            counts = tuple(r + (1-reserve_share)*((1-contact_share)*u + contact_share*v)
                           for r, u, v in zip(reserve, primary, kernel))
            cost = sum(a*a/b for a, b in zip(target, counts))
            return cost, center, contact_share, counts

        # For each center the moment is convex in the contact share.
        low, high = 0, n
        while low < high:
            mid = (low+high)//2
            if evaluate(mid)[0] <= evaluate(mid+1)[0]:
                high = mid
            else:
                low = mid+1
        candidate = evaluate(low)
        if best is None or candidate[0] < best[0]:
            best = candidate
    return best


class NativeCriticalFailureProposal:
    """Count, draw and score on either connected printer of independent positive OR triples."""

    def __init__(self, n, d, t, decorated, *, sharp=False):
        self.n, self.t, self.decorated = n, F(t), decorated
        if not (n >= 1 and 0 <= d <= n and 0 < self.t <= 1):
            raise ValueError("expected a valid degree, positive size and activity in (0,1]")
        h = thermal_table(decorated, self.t)
        packet = sum(comb(3, i)*weight for i, weight in enumerate(h))
        self.q = h[0]/packet
        self.partition = 2*(2*packet)**n
        self.contact = None
        if self.t == 1:
            self.moment, self.share = F(1), F(0)
            self.counts = tuple(F(comb(n, i)*7**(n-i), 8**n) for i in range(n+1))
        elif sharp:
            self.moment, center, weight, self.counts = sharp_critical_mixture(n, d, self.q)
            self.contact = center, weight
            self.share = F(1, n+1)
        else:
            self.moment, self.share, self.counts = critical_mixture(n, d, self.q)
        rows = [tuple(range(3*i+1, 3*i+4)) for i in range(n)]
        _, self.bits, blocks = print_native(rows, decorated)
        self.masks = literal_masks([row for block in blocks for row in block])

    def draw(self, rng=None):
        return draw_native(self.counts, self.t, self.decorated, SystemRandom() if rng is None else rng)

    def score(self, word):
        if type(word) is not int or not 0 <= word < 1 << self.bits:
            raise ValueError("expected a complete printed word")
        k = sum(((word >> (3*i)) & 7) == 0 for i in range(self.n))
        target_shell = comb(self.n, k)*self.q**k*(1-self.q)**(self.n-k)
        target = self.t**loss(self.masks, word)/self.partition
        return target*self.counts[k]/target_shell


def decimal_fraction(value):
    v = F(value)
    return D(v.numerator)/D(v.denominator)


def eta(p, r):
    return ((p-r)/((p*(1-r)).sqrt()+((1-p)*r).sqrt()))**2


def smaller_saddle(p, r, degree):
    alpha = (1-p)/p
    linear = 1-(1+alpha)*r-(1-alpha)*degree
    disc = linear**2-4*alpha*degree*(1-degree)
    return 2*degree/(linear+max(D(0), disc).sqrt())


def relative_entropy(r, p):
    return ((r*(r/p).ln() if r else D(0))
            + ((1-r)*((1-r)/(1-p)).ln() if r != 1 else D(0)))


def shell_exponent(p, r, degree):
    alpha = (1-p)/p
    z = smaller_saddle(p, r, degree)
    coefficient = (1-r)*(1+z).ln()+r*(1-alpha*z).ln()-degree*z.ln()
    entropy = -degree*degree.ln()-(1-degree)*(1-degree).ln()
    return -relative_entropy(r, p)+2*coefficient-entropy-degree*alpha.ln()


def critical_contact(p, q, *, digits=132, steps=128):
    """Numerical diagnostic only. Find the contact of the forbidden-shell exponent."""
    with localcontext() as ctx:
        ctx.prec = digits
        p, q = decimal_fraction(p), decimal_fraction(q)
        if not 0 < q < p < 1:
            raise ValueError("need 0 < q < p < 1")
        alpha = (1-p)/p

        def gap(degree):
            turn = eta(p, degree)
            lo, hi = D(0), turn
            for _ in range(steps):
                r = (lo+hi)/2
                z = smaller_saddle(p, r, degree)
                lhs = 2*r*z*(1+alpha)**2
                rhs = (1-alpha*z)**2-r*alpha*(1+z)**2/(1-r)
                if lhs < rhs:
                    lo = r
                else:
                    hi = r
            inflection = (lo+hi)/2

            def rising(r):
                z = smaller_saddle(p, r, degree)
                return ((1-r)*alpha*q**2*(1+z)**2 > r*(1-q)**2*(1-alpha*z)**2)

            if rising(inflection):
                return -2*relative_entropy(turn, q), turn
            lo, hi = D(0), inflection
            for _ in range(steps):
                mid = (lo+hi)/2
                if rising(mid):
                    lo = mid
                else:
                    hi = mid
            r = (lo+hi)/2
            return -2*relative_entropy(r, q)-shell_exponent(p, r, degree), r

        lo, hi = eta(p, q), p
        for _ in range(steps):
            degree = (lo+hi)/2
            value, _ = gap(degree)
            if value > 0:
                lo = degree
            else:
                hi = degree
        degree = (lo+hi)/2
        _, r = gap(degree)
        z = smaller_saddle(p, r, degree)
        s = (degree/(alpha*(1-degree)*z**2)).ln()
        return +degree, +r, +s
