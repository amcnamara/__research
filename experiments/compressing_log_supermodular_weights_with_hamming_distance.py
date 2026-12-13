"""Reduce the bit lengths of an exact rational log-supermodular weight.

A minimizer takes (dimension, integer_value) and returns the minimum. The sampler
takes (dimension, bit_bound, positive_weight, TV_tolerance, rng) and returns a
mask. Production bounds assume polynomial integer SFM and the LY26 bit sampler.
"""

from fractions import Fraction as F
from functools import lru_cache


def finite_minimum(d, cost):
    """Exhaustive cross-check only."""
    if d > 18:
        raise ValueError("large orders require a submodular minimization routine")
    return min(map(cost, range(1 << d)))


def rounded_log(base, value):
    """Least integer z satisfying base**(-z) <= value, including exact powers."""
    if value <= 0 or base <= 1:
        raise ValueError("positive weight and base larger than one required")
    lo, hi = -1, 1
    while base**(-lo) <= value:
        lo *= 2
    while base**(-hi) > value:
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if base**(-mid) <= value:
            hi = mid
        else:
            lo = mid
    return hi


class Support:
    """A sublattice given by signed-frame implications u=1 forces v=1, and pins."""

    def __init__(self, d, arcs=(), required=0, forbidden=0):
        import networkx as nx

        self.d = d
        graph = nx.DiGraph()
        graph.add_nodes_from(range(d))
        graph.add_edges_from(arcs)
        if len(graph) != d or min(required, forbidden) < 0 or (required | forbidden) >> d:
            raise ValueError("support index out of range")
        self.forced = [sum(1 << j for j in nx.descendants(graph, i) | {i}) for i in range(d)]
        self.maximum = sum(1 << i for i, group in enumerate(self.forced) if not group & forbidden)
        if required & ~self.maximum:
            raise ValueError("empty support")
        self.required = required

    def close(self, x):
        todo = self.required | (x & self.maximum)
        hull = 0
        while todo:
            bit = todo & -todo
            hull |= self.forced[bit.bit_length()-1]
            todo ^= bit
        return hull


class HammingProposal:
    """Use identity closure for strictly positive weights.

    With zeros, supply the exact nonempty support. The caller guarantees
    log-supermodularity and the rational bit bound on the positive values.
    """

    def __init__(self, d, bits, weight, minimum, *, support=None):
        if d < 0 or bits <= 0 or (support is not None and d != support.d):
            raise ValueError("invalid dimension or support")
        self.d = d
        self.weight = weight
        self.close = (lambda x: x) if support is None else support.close
        self.minimum = minimum
        b = max(4, d*d)
        self.base = F(b+1, b)
        # Total leakage is bounded by the Hamming sum (1+1/(16d))**d.
        self.distance = b*(16*max(1, d)-1).bit_length()
        self.fine = 2*b*bits+d*d+self.distance+1
        self.bits = 1+d*self.distance*b.bit_length()
        self.cost = lru_cache(maxsize=2048)(self._cost)
        self.low = minimum(d, self.cost)
        self.factor = self.base**self.low
        self.smoothed = lru_cache(maxsize=2048)(self._smooth)

    def _cost(self, x):
        y = self.close(x)
        k = y.bit_count()
        return (rounded_log(self.base, F(self.weight(y))) + k*(self.d-k)
                + self.fine*(x ^ y).bit_count())

    def _smooth(self, x):
        def value(y):
            return self.cost(y) + self.distance*(y ^ x).bit_count()
        return self.minimum(self.d, value)-self.low

    def evaluate(self, x):
        return self.base**(-self.smoothed(x))

    def acceptance(self, x):
        if self.close(x) != x:
            return F(0)
        p = self.factor*self.weight(x)/(2*self.evaluate(x))
        if not 0 <= p <= 1:
            raise ValueError("inconsistent evaluator or minimum")
        return p

    def trial(self, sampler, error, rng):
        if self.d <= 1:
            x = 0
            if self.d:
                p = self.evaluate(1)/(self.evaluate(0)+self.evaluate(1))
                x = int(rng.randrange(p.denominator) < p.numerator)
        else:
            x = sampler(self.d, self.bits, self.evaluate, error, rng)
        a = self.acceptance(x)
        return x if rng.randrange(a.denominator) < a.numerator else None

    def draw(self, sampler, rng, epsilon):
        eps = F(epsilon)
        if not 0 < eps < 1:
            raise ValueError("expected TV tolerance in (0,1)")
        for _ in range(4*((eps.denominator//eps.numerator).bit_length()+2)):
            x = self.trial(sampler, eps/16, rng)
            if x is not None:
                return x
        return self.close(0)

    def estimate(self, sampler, counter, rng, relative, failure):
        """Use a relative proxy count and an additive estimate of acceptance."""
        eps, delta = F(relative), F(failure)
        if not (0 < eps < 1 and 0 < delta < 1):
            raise ValueError("expected relative accuracy and failure in (0,1)")
        if self.d <= 1:
            return sum(F(self.weight(x)) for x in range(1 << self.d) if self.close(x) == x)
        guess = counter(self.d, self.bits, self.evaluate, eps/4, delta/2, rng)
        from math import ceil
        n = ceil(256*ceil(4/delta).bit_length()/(eps*eps))
        hits = sum(self.trial(sampler, eps/32, rng) is not None for _ in range(n))
        return F(2*hits, n)*guess/self.factor
