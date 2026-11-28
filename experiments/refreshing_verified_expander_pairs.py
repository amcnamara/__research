"""Uniform one-site heat bath under the strict native residual-character verifier."""

from random import SystemRandom

from sampler_local_views import mgg_edges


class VerifiedPairWalk:
    def __init__(self, n, edges):
        self.n = n
        self.edges = tuple(sorted(tuple(sorted(edge)) for edge in edges))
        if n < 1 or len(set(self.edges)) != len(self.edges):
            raise ValueError("expected a nonempty simple graph")
        self.neighbors = [0]*n
        for i, j in self.edges:
            if not 0 <= i < j < n:
                raise ValueError("invalid endpoints")
            self.neighbors[i] |= 1 << j
            self.neighbors[j] |= 1 << i
        if any(row.bit_count() > 8 for row in self.neighbors):
            raise ValueError("the verified-pair family has degree at most eight")
        self.clause_count = 7*n+2*len(self.edges)
        self.cap = (self.clause_count-1)//16

    @classmethod
    def margulis(cls, side):
        if side < 4 or side % 4:
            raise ValueError("the printed expander uses a positive side divisible by four")
        return cls(side*side, {tuple(sorted(edge)) for edge in mgg_edges(side)})

    def head_cost(self, heads):
        return heads.bit_count()+sum((heads >> i & 1)*(heads >> j & 1) for i, j in self.edges)

    def loss(self, heads, tails):
        return self.head_cost(heads)+(tails & ~heads).bit_count()

    def choices(self, heads, tails, loss, site):
        """Return every feasible replacement as (head mask, tail mask, native loss)."""
        bit = 1 << site
        conflicts = (heads & self.neighbors[site]).bit_count()
        cleared = loss-int(bool((heads | tails) & bit))-int(bool(heads & bit))*conflicts
        heads, tails = heads & ~bit, tails & ~bit
        allowed = [(heads, tails, cleared)]
        if cleared+1 <= self.cap:
            allowed.append((heads, tails | bit, cleared+1))
        raised = cleared+1+conflicts
        if raised <= self.cap:
            allowed.extend(((heads | bit, tails, raised), (heads | bit, tails | bit, raised)))
        return allowed

    def draw(self, steps, rng=None):
        """Run the specified number of attempted updates from the legal zero word."""
        if steps < 0:
            raise ValueError("negative step count")
        rng = SystemRandom() if rng is None else rng
        heads = tails = loss = 0
        for _ in range(steps):
            site = rng.randrange(self.n)
            heads, tails, loss = rng.choice(self.choices(heads, tails, loss, site))
        return heads, tails

    def old_word(self, heads, tails):
        result = {}
        for i in range(self.n):
            a, b = heads >> i & 1, tails >> i & 1
            first = 3*i+1
            result.update(((first, a), (first+1, b), (first+2, a ^ b)))
        return result

    def character_word(self, heads, tails):
        """Bits for a_i, b_i, a_i+b_i in site order, then a_i+a_j in edge order."""
        local = tuple(self.old_word(heads, tails).values())
        return local+tuple((heads >> i ^ heads >> j) & 1 for i, j in self.edges)
