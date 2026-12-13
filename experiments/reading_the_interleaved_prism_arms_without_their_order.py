"""From received permutation triples alone, recognize both cycles and count
in exponential time in the number of uncompressed real positions plus tips.
No chosen orientation, center, arm length or ordering of the triples is given.
"""
from collections import defaultdict
from itertools import product

from a_single_prism_cycle_in_each_of_two_orders import orbit, path, unrank, weights
from permuted_singletons_on_cycles_of_paired_prism_contacts import ReceivedCycles


def orientations(g):
    """Emit the oriented walks making the preceding-endpoint map a cycle."""
    adj = defaultdict(set)
    for u,v in g.require.values():
        adj[u].add(v)
        adj[v].add(u)
    if any(len(neighbors)!=2 for neighbors in adj.values()):
        return
    mark,mode = g.mark
    for start in sorted(adj[mark]):
        seq = [mark,start]
        while mark not in adj[seq[-1]] or len(seq)==2:
            v, = adj[seq[-1]]-{seq[-2]}
            seq.append(v)
        n = len(seq)
        if n!=len(g.tied):
            return
        index = {a:i for i,a in enumerate(seq)}
        p = []
        for x in seq:
            i,j = (index[a] for a in g.require[x])
            p.append(i if (i+1)%n==j else j)
        if set(p)==set(range(n)) and orbit(p):
            yield tuple(seq),tuple(p)


def segments(p):
    # The marked position is the first one-flag group. Its next flag s is
    # the start of an interval, and s+1 jumps to s+4t+1.
    n = len(p)
    if n<10 or p[2]<6 or (p[2]-2)%4:
        return
    t = (p[2]-2)//4
    a = path(t)
    size = len(a)
    # DP on start positions. A complete cover uses the same t throughout.
    previous = {1:0}
    for i in range(1,n-size+1):
        if i not in previous:
            continue
        if not all(p[i+x]==i+y for x,y in zip(a,a[1:])):
            continue
        if i+size==n:
            offsets = []
            while i:
                offsets.append(i)
                i = previous[i]
            return t,tuple(reversed(offsets))
        for k in (1,2):
            previous.setdefault(i+size+k,i)


class Recovered:
    def __init__(self,triples,marker,*,bit_cap=18):
        self.marker = marker
        self.reader = g = ReceivedCycles(triples,marker)
        self.oriented = tuple(orientations(g))
        for seq,p in self.oriented:
            result = segments(p)
            if result is not None:
                break
        else:
            raise ValueError("no interleaved decomposition at this mark")
        self.seq,self.p = seq,p
        self.t,self.offsets = t,offsets = result
        n = len(p)
        tips = {s+j for s in offsets for j in (0,8*t)}
        inner = {s+j for s in offsets for j in range(1,8*t)}
        boundary = sorted(set(range(n))-inner)
        real = set(boundary)-tips
        assert all((p[i] in real or (p[i]+1)%n in real)
                   for i in real|{s+8*t-1 for s in offsets})
        self.cost = 1<<len(boundary)
        if len(boundary)>bit_cap:
            raise ArithmeticError(("boundary size exceeds cap",len(boundary)))
        table = weights(t)
        self.rows = [[],[]]
        self.clean = [0,0]
        counts = [0,0]
        for b in product(range(2),repeat=len(boundary)):
            active = frozenset(i for i,x in zip(boundary,b) if x)
            if any((i+1)%n in active for i in active):
                continue
            def covered(u):
                return int(p[u] in active or (p[u]+1)%n in active)
            if not all(covered(i) for i in real&active):
                continue
            rank = 1
            row = []
            for s in offsets:
                l,r = int(s in active),int(s+8*t in active)
                e = covered(s+8*t-1)
                w = table[e][l][r]
                row.append((s,e,l,r,w))
                rank *= w
            mode = 2 if 0 in active else 0 if covered(0) else 1
            mark = int(mode==g.mark[1])
            counts[mark] += rank
            if not active & tips:
                self.clean[mark] += rank
            self.rows[mark].append((rank,active,row))
        self.counts = tuple(counts)
        assert sum(counts)>0

    def selection(self,bit,index):
        if bit not in (0,1) or not 0<=index<self.counts[bit]:
            raise IndexError("unavailable marker rank")
        for rank,active,row in self.rows[bit]:
            if index>=rank:
                index -= rank
                continue
            x = set(active)
            for s,e,l,r,w in row:
                index,digit = divmod(index,w)
                x.update(s+i for i in unrank(self.t,e,l,r,digit))
            assert not index
            answer = self.reader.selected({self.seq[i] for i in x})
            assert (self.marker in answer)==bit
            return answer
        raise ArithmeticError("lost marker rank")

    def draw(self,rng,*,bit=None):
        if bit is None:
            bit = int(rng.randrange(sum(self.counts))>=self.counts[0])
        return self.selection(bit,rng.randrange(self.counts[bit]))
