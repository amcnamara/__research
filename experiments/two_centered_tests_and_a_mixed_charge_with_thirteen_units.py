"""Rows on complete groups or on a proper nine-plus-one subset."""
from itertools import product
from random import Random

from weighted_demands_with_no_equal_projected_columns import Slack


class Many(Slack):
    """The kappa bit is the fixed signing, the trial bit is the live marker."""
    def __init__(self,m,kappa,seed,extra=0,subset=False):
        assert m >= 1 and extra in (0,1)
        self.sign, self.broken = kappa,False
        self.k = 60
        self.widths = [9+extra,1]+[14,0]*m
        self.n = n = 120*len(self.widths)+sum(self.widths)
        self.last = n+6
        self.header = [tuple(-(i+3) if b else i+3 for i,b in enumerate(pattern))
                       for pattern in product(range(2),repeat=3) if any(pattern)]
        self.header.extend([(-1,2,3),(1,-2,3),(self.last if kappa else -self.last,3,4)])
        self.pools = []
        rng = Random(seed)
        order = rng.sample(range(n), n)
        for d in self.widths:
            self.pools.append(tuple(order[:120+d]))
            del order[:120+d]
        assert not order
        self.subset = subset
        self.mask = [(j+6)*rng.choice((-1,1)) for j in range(n)]
        self.swaps = [rng.randrange(2) for _ in self.pools]
        self.ids = tuple(range(11,2*self.last-1,2))
        self.start = self.last+1
        self.packets = []
        seqs = [[self.mask[i] for i in pool] for pool in self.pools]
        for q in (3,5):
            start = 120 if subset else 0
            total = [1,self.last]+seqs[0][start:]+seqs[1][start:]*(4%q)
            for j in range(2,len(seqs),2):
                self.add(q,seqs[j]+seqs[j+1])
                total += seqs[j+1]
            self.add(q,total)
        self.header.extend((-3,4,-j) for j in range(self.last+1,self.start))
        if len(self.header) % 2:
            self.header.append(self.header[0])

    def word(self,a,b):
        x = [0]*self.n
        for j,pool in enumerate(self.pools):
            for i in pool[:60]:
                x[i] = 1
            h = (a,b)[j] if j<2 else 0
            for i in pool[120:120+h]:
                x[i] = 1
        return tuple(x)

    def separate(self,trial,q):
        a = (-trial-self.sign)%q
        x = self.word(a,0)
        self.controls(trial,x,field_only=q)
        return x

    def joint(self,trial):
        a,b = (9*self.sign,self.sign) if trial == self.sign else (10,1)
        assert a<=self.widths[0]
        x = self.word(a,b)
        self.controls(trial,x)
        return x
