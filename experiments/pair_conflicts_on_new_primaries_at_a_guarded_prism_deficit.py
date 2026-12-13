"""Place a graph of simultaneous changes at an exact primary deficit.

The input to this constructor includes a source SAT instance. The resulting
sampler uses only the numbered prism input. d counts new variables, not rails.
"""

from collections import Counter
from itertools import combinations
from math import prod

from two_directed_choices_at_a_six_regular_mixed_prism_guard import (
    SixGuard, literal_rows, satisfied)


class DeficitGuard:
    """Arbitrary conflict graph with one old red rail head per undirected edge."""

    def __init__(self,old,d,edges):
        self.old = old
        self.d = d
        n = old.N
        self.N = n+d
        edges = tuple(tuple(sorted(edge)) for edge in edges)
        if (d<0 or any(not 0<=i<j<d for i,j in edges) or len(set(edges))!=len(edges)
                or len(edges)>len(old.rails[1])):
            raise ValueError("need one rail site per distinct simple edge")
        self.edges = edges
        heads = {(u,b):(x,y) for u,b,x,y in old.heads}
        for j in range(d):
            heads[n+j,1] = (0,1)
        pool = set(old.pools[1])
        for site,(i,j) in zip(old.rails[1][:len(edges)],edges,strict=True):
            assert all(x in pool for x in heads[site,1])
            heads[site,1] = (n+i,n+j)
        self.heads = tuple((u,b,x,y) for (u,b),(x,y) in heads.items())
        self.clauses = literal_rows(self.heads)
        support = {frozenset(map(abs,c)) for c in self.clauses}
        assert len(support)==len(self.clauses)==2*self.N-d
        assert all(len(c)==3 for c in support)
        self.degrees = Counter(abs(x) for c in self.clauses for x in c)
        assert set(self.degrees)==set(range(1,self.N+1))
        assert max(self.degrees.values())==6+d

    def compatible(self,word,bits):
        if (len(word)!=self.old.N or len(bits)!=self.d or
                any(x not in (0,1) for x in (*word,*bits))):
            raise ValueError("wrong bit strings")
        if not satisfied(word,self.old.heads):
            return False
        if not word[0]:
            return not any(bits)
        if word[1]:
            return all(bits[i] or bits[j] for i,j in self.edges)
        return True

    @classmethod
    def cliques(cls,old,sizes):
        sizes = tuple(sizes)
        edges = []
        d = 0
        for size in sizes:
            if size<1:
                raise ValueError("need positive clique sizes")
            edges.extend(combinations(range(d,d+size),2))
            d += size
        obj = cls(old,d,edges)
        obj.sizes = sizes
        obj.no_count = 1+prod(1+c for c in sizes)
        return obj

    @classmethod
    def prescribed(cls,s,f,n,d):
        """Pad to exactly n primaries on the resulting mixed signed input.

        s is the size of the source variable list. A small request can fail
        for lack of room for that source. The residue uses at most 49 literals.
        """
        if s<1 or not f or not 0<=2*d<=n:
            raise ValueError("need a nonempty source and deficit at most half")
        f = tuple(tuple(row) for row in f)
        length = sum(map(len,f))
        t = next(j for j in range(2,50) if (n-d-15-5*(length+j))%48==0)
        padding = ((1,-1,1),)*(t%2)+((1,-1),)*((t-3*(t%2))//2)
        rows = f+padding
        h = (n-d-15-5*(length+t))//48-s
        if h<0 or 4*(s+h)<sum(2+2*(len(c)==3) for c in rows):
            raise ValueError("increase n to fit the prescribed source")
        old = SixGuard.compile(s,rows,h)
        assert old.N==n-d and 6*len(old.rails[1])==n-d+length+t+3
        if d:
            k = min(d,(3*d*d+n-d-1)//(n-d))
            q,r = divmod(d,k)
            sizes = (q+1,)*r+(q,)*(k-r)
        else:
            sizes = ()
        obj = cls.cliques(old,sizes)
        assert (obj.N,obj.d)==(n,d)
        obj.added_literals = t
        obj.extra = h
        return obj
