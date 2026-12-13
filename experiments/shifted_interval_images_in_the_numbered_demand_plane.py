"""The three nonconstant counts give a translated planar zonotope."""
from itertools import product
from random import Random

from weighted_demands_with_no_equal_projected_columns import Slack


class Plane(Slack):
    def __init__(self,storage,sign,seed):
        self.k = 60
        self.sign,self.broken = sign,False
        self.widths = [7,8,8]+[14,0]*storage
        self.n = n = 120*len(self.widths)+sum(self.widths)
        self.last = n+6
        self.header = [tuple(-(i+3) if b else i+3 for i,b in enumerate(pattern))
                       for pattern in product(range(2),repeat=3) if any(pattern)]
        self.header.extend([(-1,2,3),(1,-2,3),(self.last if sign else -self.last,3,4)])
        self.pools = []
        rng = Random(seed)
        order = rng.sample(range(n),n)
        for d in self.widths:
            self.pools.append(tuple(order[:120+d]))
            del order[:120+d]
        self.mask = [(i+6)*rng.choice((-1,1)) for i in range(n)]
        self.swaps = [rng.randrange(2) for _ in self.pools]
        self.ids = tuple(range(11,2*self.last-1,2))
        self.start = self.last+1
        self.packets = []
        seqs = [[self.mask[i] for i in group] for group in self.pools]
        for q in (3,5):
            u = seqs[0]+seqs[1]
            for i in range(3,len(seqs),2):
                self.add(q,seqs[i]+seqs[i+1])
                u += seqs[i+1]
            self.add(q,u)
            self.add(q,seqs[0]+seqs[1]*(q-1)+seqs[2]+[1,self.last]*(4%q))
        self.header.extend((-3,4,-i) for i in range(self.last+1,self.start))
        if len(self.header)%2:
            self.header.append(self.header[0])

    def word(self,a,b,c):
        x = [0]*self.n
        for i,g in enumerate(self.pools):
            h = (a,b,c)[i] if i<3 else 0
            assert 0<=h<=self.widths[i]
            for j in g[:60+h]:
                x[j] = 1
        return tuple(x)

    def joint(self):
        x = self.word(*(d*self.sign for d in self.widths[:3]))
        self.controls(self.sign,x)
        return x
