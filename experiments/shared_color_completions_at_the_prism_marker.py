"""Integer completion counts for a labelled three-shore matching at a marker."""

from collections import Counter
from dataclasses import dataclass


@dataclass
class Part:
    edges: int
    boundary: int
    counts: Counter
    children: tuple = ()

    def total(self):
        if self.boundary:
            raise ValueError("a boundary still needs its complementary uses")
        return self.counts[0,0], self.counts[1,0]

    def pairs(self):
        left,right = self.children
        closed = left.boundary & right.boundary & ~self.boundary
        for a,i in left.counts.items():
            for b,j in right.counts.items():
                if a[1] & b[1]:
                    continue
                active = a[1] | b[1]
                if active & closed != closed:
                    continue
                yield (a[0] | b[0], active & self.boundary),a,b,i,j


class SharedColorTable:
    """Labelled edges, zero-based marker index, arbitrary hashable row identifiers.

    Every table key is (marker selected here, used boundary rows).
    Exact-one is enforced on all rows internal to the processed edges.
    The two-shore control ignores the third rows.
    """

    def __init__(self,triples,marker,*,projected=False,width=None):
        self.triples = tuple(tuple(row) for row in triples)
        if any(len(t)!=3 for t in self.triples) or not 0<=marker<len(self.triples):
            raise ValueError("expected a labelled triple list and one marker edge")
        self.marker = marker
        self.width = width
        self.full = (1<<len(self.triples))-1
        self.names = {}
        self.incidence = []
        self.contacts = []
        for i,row in enumerate(self.triples):
            active = 0
            for j,u in enumerate(row[:2] if projected else row):
                if (j,u) not in self.names:
                    self.names[j,u] = len(self.incidence)
                    self.incidence.append(0)
                k = self.names[j,u]
                self.incidence[k] |= 1<<i
                active |= 1<<k
            self.contacts.append(active)
        self.peak = 0

    def boundary(self,edges,possible):
        cut = 0
        while possible:
            flag = possible & -possible
            possible ^= flag
            if self.incidence[flag.bit_length()-1] & ~edges:
                cut |= flag
        size = cut.bit_count()
        if self.width is not None and size>self.width:
            raise ValueError("edge join exceeds the boundary budget")
        self.peak = max(self.peak,size)
        return cut

    def leaf(self,i):
        if not 0<=i<len(self.triples):
            raise ValueError("unknown edge index")
        flag = 1<<i
        active = self.contacts[i]
        cut = self.boundary(flag,active)
        counts = Counter({(int(i==self.marker),cut):1})
        if cut==active:
            counts[0,0] += 1
        return Part(flag,cut,counts)

    def merge(self,left,right):
        if left.edges & right.edges:
            raise ValueError("edge lists must be disjoint")
        edges = left.edges | right.edges
        cut = self.boundary(edges,left.boundary | right.boundary)
        part = Part(edges,cut,Counter(),(left,right))
        for key,a,b,i,j in part.pairs():
            part.counts[key] += i*j
        return part

    def table(self,indices):
        result = Part(0,0,Counter({(0,0):1}))
        for i in indices:
            result = self.merge(result,self.leaf(i))
        return result

    def join(self,piece_indices):
        left = self.table(piece_indices)
        right = self.table(i for i in range(len(self.triples)) if not left.edges>>i&1)
        return self.merge(left,right).total()

    def counts(self):
        return self.table(range(len(self.triples))).total()

    def unrank(self,root,bit,index):
        """Index the labelled choices in one requested sector of a complete tree."""
        if root.edges!=self.full or root.boundary or bit not in (0,1):
            raise ValueError("expected a complete edge tree and a marker bit")
        if not 0<=index<root.counts[bit,0]:
            raise ValueError("empty sector or out-of-range completion number")
        answer = []
        stack = [(root,(bit,0),index)]
        while stack:
            node,key,k = stack.pop()
            if not node.children:
                if node.edges:
                    i = node.edges.bit_length()-1
                    if key[1] or not node.boundary:
                        answer.append(i)
                continue
            for pair,a,b,n,m in node.pairs():
                if pair!=key:
                    continue
                if k<n*m:
                    stack.extend(((node.children[0],a,k//m),(node.children[1],b,k%m)))
                    break
                k -= n*m
            else:
                raise ArithmeticError("completion missing in the joined table")
        return tuple(sorted(answer))

    def draw(self,rng,*,bit=None,root=None):
        if root is None:
            root = self.table(range(len(self.triples)))
        counts = root.total()
        if bit is None:
            bit = int(rng.randrange(sum(counts))>=counts[0])
        return self.unrank(root,bit,rng.randrange(counts[bit]))
