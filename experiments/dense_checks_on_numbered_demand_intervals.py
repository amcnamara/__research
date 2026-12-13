"""Two kernel spaces force one common zero position. A placement at the
opposite mark would need to have positive support in at least one of
the two words at *every* position.
"""
from itertools import product
from random import Random

from centered_integer_from_arbitrary_projected_charge_rows import center
from weighted_demands_with_no_equal_projected_columns import Slack


def projective(q,m):
    return [(0,)*i+(1,)+w for i in range(m)
            for w in product(range(q),repeat=m-1-i)]


def columns(n=110, seed=1):
    rng = Random(seed)
    return {q: rng.sample(projective(q,m),n) for q,m in ((3,5),(5,4))}


def checks(q,cols):
    """Systematic basis of every vector annihilating the listed generators."""
    v = [list(row) for row in zip(*cols)]
    n = len(cols)
    pivots = []
    for i in range(len(v)):
        j = next(t for t in range(n) if any(z[t]%q for z in v[i:]))
        k = next(h for h in range(i,len(v)) if v[h][j]%q)
        v[i],v[k] = v[k],v[i]
        c = pow(v[i][j],-1,q)
        v[i] = [b*c%q for b in v[i]]
        for h,row in enumerate(v):
            if h!=i:
                v[h] = [(b-row[j]*a)%q for a,b in zip(v[i],row)]
        pivots.append(j)
    result = []
    for j in range(n):
        if j in pivots:
            continue
        w = [0]*n
        w[j] = 1
        for i,pivot in enumerate(pivots):
            w[pivot] = -v[i][j]%q
        assert all(sum(a*b for a,b in zip(row,w))%q==0 for row in zip(*cols))
        result.append(tuple(w))
    return result


class Dense(Slack):
    """One signed packet row for each code check. 133 sites per group."""
    def __init__(self, matrices, sign, seed=618274):
        self.k,self.sign,self.broken = 60,sign,False
        size = len(matrices[3][0])
        self.n = n = 133*size
        self.last = n+6
        self.header = [tuple(-(i+3) if b else i+3 for i,b in enumerate(pattern))
                       for pattern in product(range(2),repeat=3) if any(pattern)]
        self.header.extend([(-1,2,3),(1,-2,3),(self.last if sign else -self.last,3,4)])
        rng = Random(seed)
        order = rng.sample(range(n),n)
        self.pools = [tuple(order[i:i+133]) for i in range(0,n,133)]
        self.mask = [(i+6)*rng.choice((-1,1)) for i in range(n)]
        self.swaps = [rng.randrange(2) for _ in self.pools]
        self.ids = tuple(range(11,2*self.last-1,2))
        self.start = self.last+1
        self.packets = []
        blocks = [tuple(self.mask[i] for i in group)+(1,self.last)
                  for group in self.pools]
        for q,rows in matrices.items():
            for w in rows:
                seq = []
                for a,g in zip(w,blocks,strict=True):
                    c = center(a,q)
                    if c:
                        seq += [x if c>0 else -x for x in g]*abs(c)
                self.add(q,seq)
        self.header.extend((-3,4,-i) for i in range(self.last+1,self.start))
        if len(self.header)%2:
            self.header.append(self.header[0])

    def word(self, excess):
        x = [0]*self.n
        for d,g in zip(excess,self.pools,strict=True):
            assert 0<=d<=13
            for j in g[:60+d]:
                x[j] = 1
        return tuple(x)
