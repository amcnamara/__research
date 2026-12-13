"""Independent exact count and indexed selection using only the recovered cycle system.

DPLL has exponential worst-case cost. In particular an empty branch in
the search never certifies that the marker sector is empty at the cap.
"""
from collections import Counter
from permuted_singletons_on_cycles_of_paired_prism_contacts import ReceivedCycles


class ChoiceCensus:
    def __init__(self,triples,marker,*,deduce=True,budget=2000):
        self.cycles = g = ReceivedCycles(triples,marker)
        self.marker = marker
        self.budget = budget
        self.vertices = {v+1 for v in g.tied}
        self.calls = 0
        clauses = []
        for i,(u,v) in g.require.items():
            clauses.extend(((-u-1,-v-1),(-i-1,u+1,v+1)))
        pairs = {frozenset(xs) for xs in g.require.values()}
        self.dead = [i for i,targets in g.require.items()
                     if all(frozenset((i,t)) in pairs for t in targets)]
        if deduce:
            clauses.extend([(-i-1,) for i in self.dead])
        i,kind = g.mark
        a,b = (v+1 for v in g.require[i])
        x = i+1
        self.cubes = []
        for bit in range(2):
            if kind==2:
                extra = [(x,)] if bit else [(-x,)]
            elif kind==1:
                extra = [(-a,),(-b,)] if bit else [(a,b)]
            else:
                extra = [(-x,),(a,b)] if bit else [(x,-a),(x,-b)]
            self.cubes.append(list(self.search(clauses+extra,set(),self.vertices)))
        self.counts = tuple(sum(1<<len(free) for fixed,free in sector) for sector in self.cubes)

    def search(self,rows,active,free):
        self.calls += 1
        if self.calls>self.budget:
            raise ArithmeticError("exact branch budget exceeded")
        while rows:
            if () in rows:
                return
            unit = {c[0] for c in rows if len(c)==1}
            if unit:
                omit = {-u for u in unit}
                if not unit.isdisjoint(omit):
                    return
                free = free-{abs(u) for u in unit}
                active = active|{u for u in unit if u>0}
                rows = [tuple(k for k in c if k not in omit) for c in rows if unit.isdisjoint(c)]
            else:
                votes = Counter(k for c in rows for k in c)
                b = max(votes,key=lambda k:(min(votes[k],votes[-k]),votes[k]))
                for val in (b,-b):
                    yield from self.search(rows+[(val,)],active,free)
                return
        yield active,tuple(sorted(free))

    def selection(self,bit,index):
        if bit not in (0,1) or not 0<=index<self.counts[bit]:
            raise ValueError("no choice at this index")
        for fixed,free in self.cubes[bit]:
            size = 1<<len(free)
            if index<size:
                values = fixed|{v for j,v in enumerate(free) if index>>j&1}
                labels = self.cycles.selected({u-1 for u in values})
                assert (self.marker in labels)==bit
                return labels
            index -= size
        raise ArithmeticError("bad cube sum")

    def draw(self,rng,*,bit=None):
        if bit is None:
            bit = int(rng.randrange(sum(self.counts))>=self.counts[0])
        return self.selection(bit,rng.randrange(self.counts[bit]))
