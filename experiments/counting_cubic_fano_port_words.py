"""Deterministic relative counts and an exact rejection draw for dispersed Fano ports."""

from fractions import Fraction as F
from math import isqrt
from random import SystemRandom

from thermal_fano_exterior_sampling import ceil_log2


class CountedPortProposal:
    """Turn certified sequential probabilities into a relative count or exact full draw."""

    def reference_word(self):
        return dict.fromkeys(self.law.ports, 0)

    def depth(self, total_log_error):
        """Depth making the sum of the conditional log errors small on every word."""
        if total_log_error <= 0:
            raise ValueError("a positive error budget is required")
        n = len(self.initial)
        error = self.initial_error
        depth = 0
        while error > total_log_error and depth < n:
            error *= self.rate
            depth += 1
        return depth

    def partition(self, relative_error):
        eps = F(relative_error)
        if not 0 < eps <= 1:
            raise ValueError("relative error must lie in (0,1]")
        zero = self.reference_word()
        _, qzero = self.word_probability(self.depth(eps/2), zero)
        return self.law.weight(zero)/qzero

    def sample(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        depth = self.depth(F(1, 8))
        zero = self.reference_word()
        _, qzero = self.word_probability(depth, zero)
        envelope = 2*self.law.weight(zero)/qzero
        while True:
            word, q = self.word_probability(depth, rng=rng)
            acceptance = self.law.weight(word)/(envelope*q)
            if not 0 < acceptance <= 1:
                raise ArithmeticError("the port proposal exceeded its certified envelope")
            if rng.randrange(acceptance.denominator) < acceptance.numerator:
                return self.law.restore(word, rng)


class PortDeletion(CountedPortProposal):
    def __init__(self, law, *, measured_bonds=False):
        self.law = law
        self.initial = {v: weights[1]/weights[0] for v, weights in law.fields.items()}
        if measured_bonds:
            # The actual decorated bonds can contract even below the dispersed thermal threshold.
            floor = F(1)
            radius = 0
            for v, odds in self.initial.items():
                links = law.neighbors[v]
                if len(links) > 3:
                    raise ValueError("the port deletion requires degree at most three")
                width = ceil_log2(max(odds, 1/odds))
                for mat in links.values():
                    cross = mat[0][0]*mat[1][1]/(mat[0][1]*mat[1][0])
                    floor = min(floor, cross, 1/cross)
                    ratios = [mat[b][j]/mat[1-b][j] for b in (0, 1) for j in (0, 1)]
                    width += ceil_log2(max(ratios))
                radius = max(radius, width)
            if floor <= F(1, 9):
                raise ValueError("a measured port bond exceeds the two-child contraction range")
            precision = 16
            while True:
                scale = 1 << precision
                root = F(isqrt(floor.numerator*scale**2//floor.denominator), scale)
                self.rate = 2*(1-root)/(1+root)
                if self.rate < 1:
                    break
                precision *= 2
            self.initial_error = F(3, 2)*len(self.initial)*radius
            return
        t = law.t
        if (1+t)**2 >= 36*t:
            raise ValueError("the uniform binary-tree contraction requires (1+t)^2 < 36t")
        precision = 16
        while True:
            scale = 1 << precision
            lower_root = F(isqrt((t.numerator*scale**2)//t.denominator), scale)
            self.rate = 2*((1-lower_root)/(1+lower_root))**2
            if self.rate < 1:
                break
            precision *= 2
        self.initial_error = 21*len(self.initial)*ceil_log2(1/self.law.t)

    def conditional_odds(self, v, fields, depth):
        links = [(w, mat) for w, mat in self.law.neighbors[v].items() if w in fields]
        if not links:
            return fields[v]
        if depth == 0:
            return F(1)
        children = dict(fields)
        del children[v]
        for w, mat in links:
            children[w] *= mat[0][1]/mat[0][0]
        odds = fields[v]
        for w, mat in links:
            # Earlier neighbors see parent 1, later neighbors see parent 0.
            # Remove the current neighbor's parent edge for its cavity odds.
            children[w] = fields[w]
            child = self.conditional_odds(w, children, depth-1)
            odds *= (mat[1][0]+mat[1][1]*child)/(mat[0][0]+mat[0][1]*child)
            children[w] *= mat[1][1]/mat[1][0]
        return odds

    def pin(self, v, b, fields):
        del fields[v]
        for w, mat in self.law.neighbors[v].items():
            if w in fields:
                fields[w] *= mat[b][1]/mat[b][0]

    def word_probability(self, depth, word=None, rng=None):
        """Score a supplied word or sample and score one using the same rationals."""
        fields, result, mass = dict(self.initial), {}, F(1)
        for v in self.law.ports:
            odds = self.conditional_odds(v, fields, depth)
            one = odds/(1+odds)
            b = (int(rng.randrange(one.denominator) < one.numerator)
                 if word is None else word[v])
            result[v] = b
            mass *= one if b else 1-one
            self.pin(v, b, fields)
        return result, mass
