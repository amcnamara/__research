"""Deterministically recover a genuine exact-one assignment from explicit local probabilities."""

from fractions import Fraction
from math import prod

from correctable_bell_outcomes_on_cubic_sat_links import CubicBellLinks


def floor_log2(x):
    """Exact for positive rational x, including x smaller than one."""
    x = Fraction(x)
    if x <= 0:
        raise ValueError("a positive argument is required")
    k = x.numerator.bit_length()-x.denominator.bit_length()
    return k-int(x < Fraction(2)**k)


class ClauseProductSearch:
    def __init__(self,rows,tables):
        self.source = CubicBellLinks(rows)
        self.tables = tuple(tuple(map(Fraction,q)) for q in tables)
        if len(self.tables) != self.source.m or any(len(q) != 8 or min(q) < 0 or sum(q) != 1
                                                    for q in self.tables):
            raise ValueError("supply one normalized nonnegative eight-word table per clause")
        self.baseline = tuple(max(range(8),key=q.__getitem__) for q in self.tables)
        self.occurrences = [[] for _ in self.tables]
        for j,row in enumerate(self.source.rows):
            for i,v in enumerate(row):
                self.occurrences[v].append((j,i))

    @staticmethod
    def mass_floor(rho):
        rho = Fraction(rho)
        if not 0 < rho <= 1:
            raise ValueError("the supplied mass floor must lie in (0,1]")
        return rho

    def failure(self,word):
        for j,symbol in enumerate(word):
            if symbol not in (1,2,4):
                return (j,)
        for group in self.occurrences:
            if len({(word[j]>>i)&1 for j,i in group}) > 1:
                return tuple(j for j,i in group)
        return ()

    def decode(self,word):
        raw = sum(symbol<<(3*j) for j,symbol in enumerate(word))
        return self.source.unrepeat(raw) if self.source.singleton(raw) else None

    def heavy(self,rho):
        rho = self.mass_floor(rho)
        suffix = [Fraction(1)]*(self.source.m+1)
        for j in reversed(range(self.source.m)):
            suffix[j] = suffix[j+1]*max(self.tables[j][s] for s in (1,2,4))
        stack = [((),Fraction(1))]
        nodes = leaves = 0
        while stack:
            prefix,p = stack.pop()
            j = len(prefix)
            nodes += 1
            if (p*suffix[j])**2 < rho**3:
                continue
            if j == self.source.m:
                leaves += 1
                answer = self.decode(prefix)
                if answer is not None:
                    return answer,nodes,leaves
                continue
            for symbol in sorted((1,2,4),key=self.tables[j].__getitem__):
                stack.append((prefix+(symbol,),p*self.tables[j][symbol]))
        return None,nodes,leaves

    def radius(self,edits,rho):
        rho = self.mass_floor(rho)
        if edits < 0:
            raise ValueError("the clause edit budget must be nonnegative")
        product_moment = prod(2-q[s] for q,s in zip(self.tables,self.baseline,strict=True))
        bits = -floor_log2(rho)
        return min(self.source.m,edits+floor_log2(product_moment/rho),(223*edits+79*bits)//7)

    def near(self,edits,rho):
        radius = self.radius(edits,rho)
        return self.search_ball(self.baseline,radius)

    def search_ball(self,baseline,radius):
        if len(baseline) != self.source.m or any(s not in range(8) for s in baseline) or radius < 0:
            raise ValueError("expected one raw word per clause and a nonnegative search radius")
        # A locked clause already agrees with the pursued completion on its successful branch.
        stack = [(tuple(baseline),0)]
        nodes = 0
        while stack:
            word,locked = stack.pop()
            nodes += 1
            failure = self.failure(word)
            if not failure:
                return self.decode(word),nodes,radius
            if locked.bit_count() == radius:
                continue
            for j in failure:
                if locked>>j & 1:
                    continue
                for symbol in sorted((1,2,4),key=self.tables[j].__getitem__):
                    if symbol != word[j]:
                        child = word[:j]+(symbol,)+word[j+1:]
                        stack.append((child,locked | (1<<j)))
        return None,nodes,radius
