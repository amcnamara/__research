"""Exact physical draws and deterministic relative counts from certified cycle-defect odds."""

from fractions import Fraction as F
from functools import lru_cache
from math import prod

from affine_physical_xor_path import local_interval
from exact_padded_old_transfer import odds_coin
from passive_packet_perfect_sample import coin
from physical_bias_on_sparse_matching_chains import prepare_physical_draw


class RailEnvelope:
    """The target mass after adding a wrong free bit i is at most roots[i]**2 times its previous mass."""
    def __init__(self, preferred, roots, pins=None):
        roots = tuple(map(F, roots))
        n = len(roots)
        self.pins = {} if pins is None else dict(pins)
        if not 0 <= preferred < 1 << n or any(not 0 < r <= 1 for r in roots):
            raise ValueError("each allowed defect needs a positive square-root bound of at most one")
        if any(j not in range(n) or b not in (0, 1) for j, b in self.pins.items()):
            raise ValueError("invalid cycle pin")
        self.anchor = preferred
        for j, b in self.pins.items():
            self.anchor = (self.anchor & ~(1 << j)) | (b << j)
        self.free = tuple((1 << j, r) for j, r in enumerate(roots) if j not in self.pins)
        self.root_mass = prod(1+r for _, r in self.free)
        self.mass = prod(1+r*r for _, r in self.free)

    def proposal(self, rng):
        word = self.anchor
        bound = F(1)
        for bit, root in self.free:
            ratio = root*root
            if coin(ratio/(1+ratio), rng):
                word ^= bit
                bound *= ratio
        return word, bound

    def prepare_label_sampler(self, selector):
        @lru_cache(maxsize=16)
        def choice(word, bound):
            return selector(((word, 1), (self.anchor, 4*bound)))

        def draw(rng):
            while True:
                word, bound = self.proposal(rng)
                if word == self.anchor:
                    if rng.randrange(4) == 0:
                        return word
                elif odds_coin(lambda: choice(word, bound)(rng) == word, rng):
                    return word
        return draw

    def heavy_labels(self, threshold):
        """Stream all words with product of their square-root defect bounds at least threshold."""
        threshold = F(threshold)
        if not 0 < threshold <= 1:
            raise ValueError("root product threshold must lie in (0,1]")
        stack = [(0, self.anchor, F(1))]
        while stack:
            i, word, weight = stack.pop()
            if i == len(self.free):
                yield word
                continue
            bit, root = self.free[i]
            if weight*root >= threshold:
                stack.append((i+1, word ^ bit, weight*root))
            stack.append((i+1, word, weight))

    def count_interval(self, epsilon, interval):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must lie in (0,1]")
        eta = epsilon/4
        lo = hi = 0
        for word in self.heavy_labels(eta/self.root_mass):
            lower, upper = interval(word, eta)
            lo += lower
            hi += upper
        # All omitted words together weigh at most eta times the true anchor.
        return lo, (1+eta)*hi


class PhysicalRails:
    """A fully specified matching path plus one certified preferred orientation and root bound per bit."""
    def __init__(self, path, preferred, roots, parity_pins=None):
        self.path = path
        roots = tuple(roots)
        if len(roots) != len(path.generators):
            raise ValueError("every cycle needs its own root bound")
        pins = path.cycle_pins({} if parity_pins is None else parity_pins)
        if pins is None:
            raise ValueError("inconsistent physical parity pins")
        self.law = RailEnvelope(preferred, roots, pins)
        self.fixed = lru_cache(maxsize=8)(lambda word: path.fixed(path.raw_word(word)))

    def prepare_sampler(self):
        return prepare_physical_draw(self.law, self.fixed, self.path.local.body)

    def count_interval(self, epsilon):
        return self.law.count_interval(epsilon, lambda word, eps: local_interval(self.fixed(word), eps))
