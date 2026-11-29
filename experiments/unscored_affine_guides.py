"""Exact uniform affine sampling using independent guide words alone.

Let S be the affine hull of the guide support. On each nonconstant linear
parity on S, both signs must have probability at least 1/(4D). A reverse
moment sum_{x in S} 1/(|S|**2 * mu(x)) <= D implies this by Cauchy–Schwarz,
but the parity condition permits missing guide atoms. The algorithm never
asks for S, its dimension, a guide score, or an origin.
"""

from fractions import Fraction as F
from math import ceil
from random import SystemRandom

from known_parent_xor_gas import scaled_coin
from partial_native_pins_from_sampler_supports import basis, outside
from passive_packet_perfect_sample import coin


def reciprocal_coin(beta, missing_coin, slack, rng):
    """Return a beta/p coin for p=1-Pr(missing), (1-p)/(1-beta) <= 1-slack.

    A round exits positively with probability beta, negatively with p-beta,
    and repeats with 1-p. Each input-coin invocation uses fresh randomness.
    """
    if not 0 < beta < 1 or not 0 < slack < 1:
        raise ValueError("the reciprocal factory needs a positive scale and slack below one")
    while not coin(beta, rng):
        if not scaled_coin(1/(1-beta), missing_coin, slack, rng):
            return False
    return True


def _character(word, mask):
    return -1 if (word & mask).bit_count() % 2 else 1


class UnscoredAffineGuide:
    def __init__(self, n, D, guide):
        if type(n) is not int or n < 0:
            raise ValueError("the ambient dimension must be a nonnegative integer")
        self.D = F(D)
        if self.D < 1:
            raise ValueError("the hyperplane or reverse-moment bound must be at least one")
        self.n = n
        self.N = 1 << n
        self.e = 10*n+10
        self.eta = F(1, 1 << self.e)
        self.u = ceil(12*self.D) | 1
        self.r = (self.e+n+3) | 1
        self.B = ceil(4*self.D*(n+4))
        self.A = (1-self.eta)/(self.eta*(1 << self.r))
        self.guide = guide

    def _word(self, rng):
        word = self.guide(rng)
        if type(word) is not int or not 0 <= word < self.N:
            raise ValueError("the guide returned a word outside the supplied ambient cube")
        return word

    def _xor(self, count, rng):
        word = 0
        for _ in range(count):
            word ^= self._word(rng)
        return word

    def ordinary(self, rng):
        """An odd XOR stays in the same affine support, including shifted supports."""
        return self._xor(self.u*self.r, rng)

    def support_gate(self, x, rng, *, a=None):
        """Open with probability 1/2 on the affine hull, zero outside."""
        if a is None:
            a = self._word(rng)

        def spanned():
            differences = (self._word(rng) ^ a for _ in range(self.B))
            return not outside(x ^ a, basis(differences))

        if not spanned():
            return False
        # A nontrivial dual character is missed with probability <= exp(-B/(4D)).
        # A union bound over fewer than N such characters is below 1/16.
        return reciprocal_coin(F(1, 2), lambda: not spanned(), F(1, 2), rng)

    def doubled_sign(self, a, character, rng):
        """Mean 2*c**u, where c=E[chi(Y XOR a)]. Requires a nontrivial character on S-a."""
        while True:
            proposed = 1 if rng.randrange(2) == 0 else -1

            def mismatch():
                # The shift appears once because u is odd.
                return proposed != _character(self._xor(self.u, rng) ^ a, character)

            # With |c**u| < 1/4 the scaled mismatch probability is at most 5/6.
            if not scaled_coin(F(4, 3), mismatch, F(1, 6), rng):
                return proposed

    def character_sign(self, x, a, character, rng):
        """One ambient Fourier character's residual sign contribution."""
        def detected():
            return any(_character(self._word(rng) ^ a, character) < 0
                       for _ in range(self.u))

        if not detected():
            return 1
        # Each sign has probability >=1/(4D) when the character is nontrivial.
        # A fresh detection batch misses with probability at most exp(-3).
        if not reciprocal_coin(F(3, 4), lambda: not detected(), F(1, 2), rng):
            return 1
        if coin(F(1, 3), rng):
            return -1
        # Unconditional weight (2/3)*(2*A)=4*A/3 on the product branch.
        if coin(2*self.A, rng):
            result = -_character(x ^ a, character)
            for _ in range(self.r):
                result *= self.doubled_sign(a, character, rng)
            return result
        return 1 if rng.randrange(2) == 0 else -1

    def residual_sign(self, x, a, rng):
        """For x in S the sign mean is [1/|S|-(1-eta)*Pr(ordinary=x)]/eta."""
        return self.character_sign(x, a, rng.randrange(self.N), rng)

    def correction(self, rng):
        """Sample the normalized residual law. The reference is fresh and fixed for this draw."""
        a = self._word(rng)
        while True:
            x = rng.randrange(self.N)
            if not self.support_gate(x, rng, a=a):
                continue

            def negative():
                return self.residual_sign(x, a, rng) < 0

            # R(x) >= 1/(2N); 2*Pr(negative) = 1-R(x).
            if not scaled_coin(F(2), negative, F(1, 2*self.N), rng):
                return x

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        if coin(self.eta, rng):
            return self.correction(rng)
        return self.ordinary(rng)


def sample_unscored_affine(n, D, guide, rng=None):
    """Uniform draw on the unknown affine hull of the independent callback guide(rng)."""
    return UnscoredAffineGuide(n, D, guide).draw(rng)
