"""Cut-shore pseudoexpectations with one incompatible corner charge."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


class Grid:
    def __init__(self, side):
        self.n = side*side
        self.adj = [[] for _ in range(self.n)]
        self.edges = []
        for v in range(self.n):
            nxt = ([v+1] if v%side<side-1 else []) + ([v+side] if v+side<self.n else [])
            for w in nxt:
                i = len(self.edges)
                self.adj[v].append((w,i))
                self.adj[w].append((v,i))
                self.edges.append((v,w))
        self.star = [sum(1<<i for _,i in adj) for adj in self.adj]
        self.cache = {0:1}

    def moment(self, mask):
        if mask not in self.cache:
            spin = [-1] * self.n
            spin[0] = 0
            stack = [0]
            while stack:
                v = stack.pop()
                for w,i in self.adj[v]:
                    expected = spin[v] ^ ((mask>>i)&1)
                    if spin[w]<0:
                        spin[w] = expected
                        stack.append(w)
                    elif spin[w]!=expected:
                        self.cache[mask]=0
                        return 0
            self.cache[mask] = (-1 if sum(spin)>self.n//2 else 1)
        return self.cache[mask]

    def local(self, bits):
        moments = [self.moment(sum(1<<i for j,i in enumerate(bits) if q>>j&1))
                   for q in range(1<<len(bits))]
        return [Fraction(sum(v*(-1)**((q&x).bit_count()) for q,v in enumerate(moments)),len(moments))
                for x in range(len(moments))]


def grid_control():
    side=40
    g=Grid(side)
    picked=[0,1,side,side+1,side+2,2*side+1,side*side//2,side*side-1]
    for v in picked:
        bits=[i for _,i in g.adj[v]]
        law=g.local(bits)
        assert sum(law)==1 and min(law)>=0
        assert all(x==0 or mask.bit_count()%2==int(v==0) for mask,x in enumerate(law))
    rng=Random(713)
    indices={0,*[g.star[v] for v in picked]}
    for v in picked:
        bits=[i for _,i in g.adj[v]]
        for i in bits:
            indices.add(1<<i)
            indices.add(g.star[v]^(1<<i))
    for _ in range(15):
        indices.add(sum(1<<i for i in rng.sample(range(len(g.edges)),2)))
    # Verify the exact signed Gram blocks rather than a numerical PSD tolerance.
    todo=set(indices)
    sizes=[]
    while todo:
        a=min(todo)
        block={b:g.moment(a^b) for b in todo if g.moment(a^b)}
        assert all(g.moment(b^c)==block[b]*block[c] for b in block for c in block)
        assert all(g.moment(b^c)==0 for b in block for c in todo-block.keys())
        todo.difference_update(block)
        sizes.append(len(block))
    for v in picked:
        for a in indices:
            assert g.moment(a^g.star[v])==(-1 if v==0 else 1)*g.moment(a)
    return len(indices), len(sizes), max(sizes)


def circuit_control():
    for row in product(range(2), repeat=3):
        lifts=[(a,b,c) for a,b,c in product(range(2),repeat=3)
               if row[0]+a+b==row[1]+b+c==row[2]+c+a==1]
        assert len(lifts)==sum(row)%2
    # A 3x3 grid has 2^(12-9+1) even subgraphs and no odd-corner extension.
    g=Grid(3)
    counts=defaultdict(int)
    for word in range(1<<len(g.edges)):
        parity=[(word&s).bit_count()%2 for s in g.star]
        if not any(parity[1:]):
            counts[parity[0]]+=1
    assert dict(counts)=={0:16}
    return counts[0]


if __name__=='__main__':
    print("exact moment indices, signed Gram blocks and largest block",grid_control())
    print("actual even-grid lifts; odd corner impossible",circuit_control())
