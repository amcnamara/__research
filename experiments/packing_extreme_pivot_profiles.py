"""Encode bounded three-dimensional matching in sparse fair-site pivot profiles."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, floor

from critical_bias_of_independent_exterior_components import two_rate


H0 = two_rate(Fraction(1,4), Fraction(1,4))
CRITICAL_FRACTION = 1-Fraction(3,32)/H0


class PackingPivots:
    """Variables choose triples. Each triangle group permits at most one marked label."""

    def __init__(self, triples):
        triples = tuple(map(tuple,triples))
        if any(len(t) != 3 for t in triples) or len(set(triples)) != len(triples):
            raise ValueError("the input must list distinct three-dimensional triples")
        occurrences = defaultdict(list)
        for label,triple in enumerate(triples,1):
            for i,element in enumerate(triple):
                occurrences[(i,element)].append(label)
        if any(len(g)>3 for g in occurrences.values()):
            raise ValueError("each element may belong to at most three triples")
        self.triples = triples
        self.groups = []
        self.doubletons = 0
        self.pivots = len(triples)
        for labels in occurrences.values():
            if len(labels) == 3:
                self.groups.append(tuple(labels))
            if len(labels) == 2:
                d,u,v = range(self.pivots+1,self.pivots+4)
                self.groups.extend(((*labels,d),(d,u,v)))
                self.pivots += 3
                self.doubletons += 1

    def gap_padding(self, shore_size, gap):
        """Number of K1024 pairs placing the two matching promises around the cutoff."""
        gap = Fraction(gap)
        if shore_size < 1 or not 0 < gap < 1:
            raise ValueError("positive shore size and a gap strictly between zero and one required")
        if any(len({t[i] for t in self.triples}) > shore_size for i in range(3)):
            raise ValueError("the declared shore size omits a named element")
        deficit = CRITICAL_FRACTION*comb(1024,2)-512
        midpoint = (1-gap/2)*shore_size+self.doubletons
        return floor((midpoint-CRITICAL_FRACTION*self.pivots)/deficit)

    def rows(self, padding=0, order=1024, half=15):
        """Stream every signed row, with separate private path edges connecting adjacent pivots."""
        if padding < 0 or order < 3 or half < 4:
            raise ValueError("invalid padding clique or bank size")
        clique_size = comb(order,2)
        count = self.pivots+padding*clique_size
        first_triangle = 2*count+2
        first_clique = first_triangle+6*len(self.groups)
        first_private = first_clique+2*order*padding
        incidence = defaultdict(list)
        for i,labels in enumerate(self.groups):
            base = first_triangle+6*i
            for p,(a,b) in zip(labels,((0,1),(1,2),(0,2))):
                incidence[p].append((base+a,base+b,base+3+a,base+3+b))

        def pivot_rows(p, contacts):
            for a,b,c,d in contacts:
                yield p,a,b
                yield -p,c,d
            for side,sign in enumerate((1,-1)):
                for j in range(half-len(contacts)):
                    a = first_private+4*half*(p-1)+2*(half*side+j)
                    b = a+1 if j else count+p+1-side
                    yield sign*p,a,b

        for p in range(1,self.pivots+1):
            yield from pivot_rows(p,incidence[p])
        for cell in range(padding):
            start = first_clique+2*order*cell
            for i,(a,b) in enumerate(combinations(range(order),2),1):
                p = self.pivots+cell*clique_size+i
                yield from pivot_rows(p,[(start+a,start+b,start+order+a,start+order+b)])
