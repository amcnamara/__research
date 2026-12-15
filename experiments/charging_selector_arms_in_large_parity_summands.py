"""Use the signs of free selectors instead of listing every target.

All names in a product are one-bit masks. Only complete product vectors
are used for the partition, even when the affine rank is positive.
"""
from collections import defaultdict

from bisecting_the_residual_implications_of_hidden_parity_gates import Node, up
from recovering_a_low_loss_partition_of_parity_products import Recovered, raw


def analyze(gates, fixed, value):
    """Contract active parities. Return (offers, forced off) or None."""
    edges = defaultdict(list)
    selectors = set()
    for i,b,u,v,e in gates:
        if not i & fixed:
            selectors.add(i)
        elif bool(i & value) == b and not (u|v) & fixed:
            edges[u].append((v,e))
            edges[v].append((u,e))

    root, shift = {}, {}
    for r in edges:
        if r in root:
            continue
        root[r],shift[r] = r,0
        stack = [r]
        while stack:
            u = stack.pop()
            for v,e in edges[u]:
                if v in root:
                    if shift[u]^shift[v] != e:
                        return None
                else:
                    root[v],shift[v] = r,shift[u]^e
                    stack.append(v)
    for i,b,u,v,e in gates:
        if i in selectors and u in root and root[u] == root.get(v):
            if shift[u]^shift[v] != e:
                return (), (i,1-b)

    active = {root.get(i,i) for i in selectors}
    # One representative for an odd incidence with a passive component.
    # Also keep one for a pair internal to such a component.
    outside, internal = {}, {}
    for i,b,u,v,e in gates:
        if i in selectors:
            classes = [root.get(t,t) for t in (u,v) if not t & fixed]
            passive = [a for a in classes if a not in active]
            if len(passive)==2 and passive[0]==passive[1]:
                internal.setdefault((i,b),passive[0])
            elif passive:
                outside.setdefault((i,b),passive[0])
    # Odd incidences have priority. With none on that arm, an internal
    # pair may still make a disabling request at a deleted component.
    offers = selectors.union((internal|outside).values())
    assert len(offers)<=3*len(selectors)
    return offers, None


class Arms(Recovered):
    def __init__(self,n,H,*,order=None):
        H=list(H)
        super().__init__(n,H,max(1,len(H)),0,order=order)
        assert not self.deficit
        self.a=max((len({i for i,b,u,v,e in G}) for G in self.gates.values()),default=0)
        self.forced_off=0
        self.max_offers=0

    def node(self,fixed=0,value=0,audit=None):
        while True:
            state=up(self.H,fixed,value)
            if state is None:
                return Node("NO",fixed,value)
            fixed,value=state
            for G in self.gates.values():
                result=analyze(G,fixed,value)
                if result is None:
                    return Node("NO",fixed,value)
                if result[1] is not None:
                    i,b=result[1]
                    assert not i&fixed
                    fixed |= i
                    value |= b*i
                    self.forced_off+=1
                    break
            else:
                return super().node(fixed,value,audit)

    def offers(self,s):
        picks=set()
        for a in s.origins:
            local,off=analyze(self.gates[a],s.fixed,s.value)
            assert off is None
            picks.update(local)
        self.max_offers=max(self.max_offers,len(picks))
        yield from sorted(picks)


def public(N,rows,k,a,logs=None):
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job=Arms(r.chart.n,raw.corner_list(r))
        except ValueError:
            continue
        if job.a>a:
            continue
        log=dict(a=job.a,d=job.d,width_before=job.width,rank=job.rank)
        ans,w=job.trial(k,log)
        log.update(forced_off=job.forced_off,max_offers=job.max_offers)
        if logs is not None:
            logs.append(log)
        if ans=="NO":
            return ans,None
        if ans=="YES":
            out=r.lift(w)
            assert not raw.values(rows,raw.point(N,out))
            return ans,out
    return "OPEN",None
