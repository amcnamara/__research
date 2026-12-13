"""One spare change at a two-constant guard of density 2n-1.

Three attachments to a SixGuard. Input heads and position arrays are
available to the reduction only. No old coordinates go to the receiver.
"""

from collections import Counter

from two_directed_choices_at_a_six_regular_mixed_prism_guard import (
    SixGuard, literal_rows, satisfied)


class OneSpare:
    """Keep the old projection exactly. Enumerate possible extensions of one word."""

    def __init__(self,g,mode="balanced"):
        if mode not in ("fresh","chain","balanced"):
            raise ValueError("unknown attachment")
        self.mode = mode
        self.old = g
        self.N = g.N+1
        z = g.N
        q = g.pools[1]
        self.ends = u,v = q[-2:]
        rows = {(i,b):(x,y) for i,b,x,y in g.heads}
        rows[z,1] = (0,1)
        if mode != "fresh":
            assert rows[u,1]==(v,0) and rows[v,1]==(0,1)
            rows[u,1] = (v,z)
            rows[v,1] = (0,z)
        if mode == "balanced":
            # Each of q[0],q[1] is present three times in the sorted
            # first half of the inactive red targets.
            for rail_index,j in ((0,0),(3,1)):
                name = g.rails[1][rail_index]
                x,y = rows[name,1]
                assert x==q[j] and y in q and x!=y
                rows[name,1] = (z,y)
        self.heads = tuple((i,b,x,y) for (i,b),(x,y) in rows.items())
        self.clauses = literal_rows(self.heads)
        assert len(rows)==2*self.N-1
        support = {frozenset(map(abs,c)) for c in self.clauses}
        assert len(support)==len(rows) and all(len(c)==3 for c in support)
        self.degrees = Counter(abs(x) for c in self.clauses for x in c)
        expected = {"fresh": {1:1,6:self.N-3,7:2},
                    "chain": {3:1,6:self.N-1},
                    "balanced": {5:3,6:self.N-3}}
        assert Counter(self.degrees.values())==expected[mode]

    @classmethod
    def compile(cls,n,clauses,extra=0,mode="balanced"):
        return cls(SixGuard.compile(n,clauses,extra),mode)

    def extensions(self,old):
        if (len(old)!=self.N-1 or not all(b in (0,1) for b in old)
                or not satisfied(old,self.old.heads)):
            raise ValueError("expected a satisfying word of the old guard")
        u,v = self.ends
        choices = []
        if self.mode=="fresh" or old[u]<=old[v]:
            choices.append(0)
        if old[0]:
            choices.append(1)
        out = tuple(tuple(old)+(b,) for b in choices)
        assert out and all(satisfied(w,self.heads) for w in out)
        return out

    def project(self,word):
        if (len(word)!=self.N or not all(b in (0,1) for b in word)
                or not satisfied(word,self.heads)):
            raise ValueError("expected a satisfying extended word")
        old = tuple(word[:-1])
        assert tuple(word) in self.extensions(old)
        return old
