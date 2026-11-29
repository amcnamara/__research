"""State-preparation probabilities and query schedules for disjoint signed OR triples."""

from fractions import Fraction as F
from math import comb

from polynomial_tilts_for_independent_clauses import amplitude


class RadialRowQueryTilt:
    """A coherent Walsh protocol specified by real rational radial coefficients.

    Each occupied slot of the query batch addresses one triple and uses a
    three-bit Fourier answer character. The query model permits a coherent
    superposition of these schedules. Slots with a zero mask do nothing.
    """

    def __init__(self, n, coefficients):
        self.coefficients = tuple(map(F, coefficients))
        self.n = n
        self.queries = len(self.coefficients)-1
        if not 0 <= self.queries <= n or n < 1 or not any(self.coefficients):
            raise ValueError("need a nonzero polynomial of degree at most n and n positive")
        # Row r gives the sum of squared amplitudes of all r-packet suffixes,
        # after the prefix has already used j occupied packets.
        end = [v*v for v in self.coefficients] + [F(0)]
        self.suffix = [end]
        for _ in range(n):
            last = self.suffix[-1]
            self.suffix.append([last[j]+7*last[j+1] for j in range(self.queries+1)] + [F(0)])

    def next_mask(self, remaining, used):
        """Eight squared rotation entries at one step of coherent preparation."""
        if not (1 <= remaining <= self.n and 0 <= used <= self.queries):
            raise ValueError("invalid remaining length or occupied count")
        total = self.suffix[remaining][used]
        if not total:
            raise ValueError("prefix has zero mass")
        following = self.suffix[remaining-1]
        return (following[used]/total,) + (following[used+1]/total,)*7

    def terminal_sign(self, used):
        """Phase of a supported branch before the row-oracle calls."""
        c = self.coefficients[used]
        if not c:
            raise ValueError("terminal mask has zero mass")
        return (-1 if c < 0 else 1) * (-1)**used

    def schedule(self, masks):
        if len(masks) != self.n or any(type(m) is not int or not 0 <= m < 8 for m in masks):
            raise ValueError("expected one three-bit mask per original row")
        occupied = tuple((row, mask) for row, mask in enumerate(masks) if mask)
        if len(occupied) > self.queries:
            raise ValueError("query cap exceeded")
        return occupied + ((0,0),)*(self.queries-len(occupied))

    def word_probability(self, raw_triples, forbidden):
        """Normalized output probability; this off-line score uses the actual corners."""
        if len(raw_triples) != self.n or len(forbidden) != self.n:
            raise ValueError("need both complete arrays of triples")
        if any(not 0 <= x < 8 for row in (raw_triples,forbidden) for x in row):
            raise ValueError("expected three-bit raw triples and corners")
        failed = sum(x == f for x,f in zip(raw_triples,forbidden))
        return amplitude(self.n, failed, self.coefficients)**2/(8**self.n*self.suffix[-1][0])

    def pass_probability(self, max_loss):
        if max_loss < 0:
            return F(0)
        norm = 8**self.n*self.suffix[-1][0]
        return sum(comb(self.n,j)*7**(self.n-j)*amplitude(self.n,j,self.coefficients)**2
                   for j in range(min(self.n,max_loss)+1))/norm


def classical_pass_probability(n, queries, max_loss):
    if not 0 <= queries <= n:
        raise ValueError("invalid read count")
    unseen = n-queries
    return F(sum(comb(unseen,j)*7**(unseen-j) for j in range(min(unseen,max_loss)+1)),8**unseen)
