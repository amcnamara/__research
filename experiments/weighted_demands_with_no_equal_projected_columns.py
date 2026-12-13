"""Two token intervals with slack six and one. Private field rows split both."""
from itertools import product
from random import Random

from mixed_charge_rows_with_both_projection_obstructions import Mixed


POINTS = ((1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1), (1,-1), (-1,1))


class Slack(Mixed):
    def __init__(self, scale, sign, seed):
        assert scale >= 1 and sign in (0,1)
        self.sign, self.broken = sign, False
        self.k = k = 60*scale
        self.n = n = 4*k+7
        self.last = n+6
        self.header = [tuple(-(i+3) if b else i+3 for i, b in enumerate(pattern))
                       for pattern in product(range(2), repeat=3) if any(pattern)]
        self.header.extend([(-1, 2, 3), (1, -2, 3),
                            (self.last if sign else -self.last, 3, 4)])
        rng = Random(seed)
        self.mask = [(i+6)*rng.choice((-1,1)) for i in range(n)]
        order = rng.sample(range(n), n)
        self.pools = (tuple(order[:2*k+6]), tuple(order[2*k+6:]))
        self.swaps = [rng.randrange(2) for _ in self.pools]
        self.ids = tuple(range(11,2*self.last-1,2))
        self.start = self.last+1
        self.packets = []
        for q in (3,5):
            total = [1,self.last]
            for h, pool in enumerate(self.pools):
                names = [self.mask[j] for j in pool]
                total.extend(names*(1+int(q == 5 and h == 1)))
                for j in range(0,len(names),8):
                    block = names[j:j+8]
                    if len(block) < 2:
                        continue
                    for coord in zip(*POINTS[:len(block)]):
                        seq = [v for v, c in zip(block,coord,strict=True)
                               for _ in range(c % q)]
                        self.add(q,seq)
            self.add(q,total)
        self.header.extend((-3,4,-j) for j in range(self.last+1,self.start))
        if len(self.header) % 2:
            self.header.append(self.header[0])

    def honest(self):
        x = [0]*self.n
        for pool in self.pools:
            for j, i in enumerate(pool):
                x[i] = int(j % 8 < 4) if j < 2*self.k else self.sign
        return x

    def separate(self, trial, q):
        x = [0]*self.n
        for pool in self.pools:
            for j, i in enumerate(pool[:2*self.k]):
                x[i] = int(j % 8 < 4)
        g = self.pools[0][-6:]
        count = next(j for j in (0,2,3,4) if (j+self.sign+trial)%q == 0)
        for j in ((0,2,5) if count == 3 else range(count)):
            x[g[j]] = 1
        self.controls(trial,x,field_only=q)
        return x

    def score(self, mark, x, dummy=0):
        assert self.k == 60  # the inherited explicit token writer has sixty rows
        return super().score(mark,x,dummy)

    def sizes(self):
        """The scale-one costs can also be compared with score()."""
        a = self.start-1
        c = len(self.header)
        for _, _, raw, _, _, start in self.modules():
            c += len(raw)
            a = start-1
        k = self.k
        for pool in self.pools:
            n = len(pool)
            a += 2*k*(2*n-2)
            c += 2*k*(4*(n-2)+2+n)+k*(k-1)*n
        return a,c,2*a+7*c
