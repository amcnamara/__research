"""Exact signed marker census in the order of the one recovered paired cycle.

Keep active flags with an unevaluated incident request. The row count through
a cut, rather than the number of complete words, is subject to the budget.
"""
from collections import defaultdict

from permuted_singletons_on_cycles_of_paired_prism_contacts import ReceivedCycles


class CycleCensus:
    def __init__(self,triples,marker,*,cap=65536,keep=True):
        self.model = g = ReceivedCycles(triples,marker)
        self.marker = marker
        adj = defaultdict(set)
        for u,v in g.require.values():
            adj[u].add(v)
            adj[v].add(u)
        if any(len(q)!=2 for q in adj.values()):
            raise ValueError("require one simple paired cycle")
        at,kind = g.mark
        path = [at,min(adj[at])]
        while at not in adj[path[-1]] or len(path)==2:
            u, = adj[path[-1]]-{path[-2]}
            path.append(u)
        if len(path)!=len(g.tied):
            raise ValueError("multiple paired cycles")
        self.order = path
        number = {u:i for i,u in enumerate(path)}
        factors = [[] for _ in path]
        drop = list(range(len(path)))
        for i,(a,b) in g.require.items():
            row = number[i],number[a],number[b]
            end = max(row)
            factors[end].append(row)
            for x in row:
                drop[x] = max(drop[x],end)
        forget = [[] for _ in path]
        for i,t in enumerate(drop):
            forget[t].append(i)
        # A state holds (the observed marker if available, occupied live flags).
        keys = {(None,frozenset()):1}
        live = set()
        self.trace = []
        self.width = self.peak = self.work = 0
        for j,local in enumerate(factors):
            live.add(j)
            live.difference_update(forget[j])
            remember = frozenset(live)
            self.width = max(self.width,len(live))
            ways = defaultdict(int)
            trace = defaultdict(list)
            for prev,mass in keys.items():
                bit,held = prev
                for value in (0,1):
                    self.work += 1
                    chosen = held|{j} if value else held
                    out = bit
                    for e,a,b in local:
                        q = int(a in chosen)+int(b in chosen)
                        if q>1 or (e in chosen and not q):
                            break
                        if e==0:
                            actual = 2 if e in chosen else 0 if q else 1
                            out = int(actual==kind)
                    else:
                        key = out,chosen & remember
                        ways[key] += mass
                        if keep:
                            trace[key].append((mass,prev,value))
            if len(ways)>cap:
                raise ArithmeticError(("cycle row cap",j,len(ways),self.width))
            if keep:
                self.trace.append(trace)
            self.peak = max(self.peak,len(ways))
            keys = ways
        self.counts = tuple(keys.get((b,frozenset()),0) for b in (0,1))
        assert sum(self.counts)==sum(keys.values()) and sum(keys.values())>0

    def selection(self,bit,index):
        if not self.trace:
            raise ValueError("counting without a backtrace")
        if bit not in (0,1) or not 0<=index<self.counts[bit]:
            raise IndexError("marker sector or rank unavailable")
        key = bit,frozenset()
        active = set()
        for i in reversed(range(len(self.trace))):
            for mass,prev,value in self.trace[i][key]:
                if index<mass:
                    key = prev
                    if value:
                        active.add(self.order[i])
                    break
                index -= mass
            else:
                raise ArithmeticError("lost rank during backtrace")
        assert key==(None,frozenset()) and not index
        selected = self.model.selected(active)
        assert (self.marker in selected)==bit
        return selected

    def draw(self,rng,*,bit=None):
        if bit is None:
            bit = int(rng.randrange(sum(self.counts))>=self.counts[0])
        return self.selection(bit,rng.randrange(self.counts[bit]))


def draw_from_received_join(model,rng,*,cap=65536):
    """Exact thermal exterior, using the measured inversion and integer ground weights."""
    c = CycleCensus(model.triples,model.marker,cap=cap)
    return model.draw(c.counts,c.draw,rng)
