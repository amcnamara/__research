"""Two paired contacts and one incoming singleton at every right cell.

Flag i means that the left cell i uses both of its tied contacts.
pairs[j] lists the two flags that meet at right cell j.
sigma[i] is the target right cell of the remaining contact of left cell i.
"""
from collections import defaultdict
from itertools import product

from a_three_way_copy_in_simple_bipartite_prism_exchanges import (
    E,Network,selected,Split,bitset)
from fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism import PairedGraph


def triangles(n):
    assert n%3==0
    return tuple((j-1 if j%3 else j+2,j+1 if j%3!=2 else j-2) for j in range(n))


class CycleContacts:
    def __init__(self,pairs,sigma):
        self.pairs = tuple(map(tuple,pairs))
        self.sigma = tuple(sigma)
        n = self.n = len(self.sigma)
        if not n or sorted(self.sigma)!=list(range(n)) or len(self.pairs)!=n:
            raise ValueError("require a singleton permutation")
        self.sources = [None]*n
        for i,j in enumerate(sigma):
            self.sources[j] = i
        near = defaultdict(list)
        for j,(u,v) in enumerate(self.pairs):
            if len({u,v,self.sources[j]})!=3:
                raise ValueError("two contacts between the same cells")
            near[u].append((j,0))
            near[v].append((j,1))
        if set(near)!=set(range(n)) or any(len(r)!=2 for r in near.values()):
            raise ValueError("the paired graph must be a union of cycles")
        links = tuple(((n+i,k),other) for i in range(n)
                      for k,other in enumerate(near[i]+[(sigma[i],2)]))
        self.net = Network((E,)*n+(2,)*n,links,())
        self.base = (4,)*(2*n)
        self.triples,self.labels = self.net.emit(self.base)

    def modes(self,chosen):
        cover = set()
        right = []
        for j,(u,v) in enumerate(self.pairs):
            if u in chosen and v in chosen:
                raise ValueError("two chosen flags meet")
            if u in chosen or v in chosen:
                cover.add(j)
            right.append(1 if u in chosen else 2 if v in chosen else 4)
        if any(self.sigma[i] not in cover for i in chosen):
            raise ValueError("chosen flag would have to provide its own singleton")
        return tuple(right)+tuple(3 if i in chosen else 0 if self.sigma[i] in cover
                                 else 4 for i in range(self.n))

    def selection(self,chosen):
        labels = selected(self.labels,self.modes(chosen))
        assert len(labels)==6*self.n
        for k in range(3):
            assert len({self.triples[e][k] for e in labels})==len(labels)
        return labels

    def program(self,inverted=False):
        # Position zero reads the singleton. Position one reads the
        # first tied contact. For inverse agreement the second must be off.
        rows = []
        for k in range(3):
            by_address = defaultdict(list)
            for i,t in enumerate(self.triples):
                by_address[t[k]].append(i)
            for name in sorted(by_address):
                rows.append(tuple(i+1 for i in sorted(
                    by_address[name],key=lambda i:(i%9 not in (0,4,8),i))))
        assert rows[0]==(1,2,3)
        return Split(rows,inverted=inverted,by_color=True)

    def direct(self):
        """Independent census. Try all three rotation choices at the left cells."""
        for which in product((0,3,4),repeat=self.n):
            if all((which[a]==3)+(which[b]==3)+(which[s]==4)==1
                   for (a,b),s in zip(self.pairs,self.sources)):
                yield frozenset(i for i,x in enumerate(which) if x==3)

    @classmethod
    def triangle_system(cls,permutation):
        return cls(triangles(len(permutation)),permutation)

    @classmethod
    def shift(cls,n):
        return cls([((j-1)%n,j) for j in range(n)],[(i+2)%n for i in range(n)])


class ReceivedCycles(PairedGraph):
    """Read the reduced Boolean system from an unordered indexed Latin projection."""

    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        if any(d!=2 for v,d in self.graph.degree()):
            raise ValueError("right cell lacks degree two in the pair graph")
        self.require = {e:tuple(k for _,_,k in self.graph.edges(v,keys=True))
                        for e,v in self.single.items()}
        assert len(set(self.single.values()))==len(self.vertices)

    def selected(self,m):
        if not m<=set(self.tied) or any(
                (int(a in m)+int(b in m) not in ((1,) if e in m else (0,1)))
                for e,(a,b) in self.require.items()):
            raise ValueError("invalid simultaneous activation")
        labels = set()
        for e,(a,b) in self.require.items():
            k = 2 if e in m else 0 if a in m or b in m else 1
            labels.update(self.tied[e][k].labels)
            (wire,) = set(self.tied[e][1].wires) if k==1 else {
                w for f in (a,b) if f in m for w in self.tied[f][2].wires
                if self.endpoint[w]==self.single[e]}
            labels.update(self.vertices[self.single[e]][wire].labels)
        assert len(labels)==6*len(self.tied)
        return tuple(sorted(labels))


def compact(enabled):
    f = [3,4,5,1,0,6,2,7,8]
    if not enabled:
        f[2],f[5] = f[5],f[2]
    return CycleContacts.triangle_system(f)
