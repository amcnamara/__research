"""One initial restriction for all affine residues in public parity blocks.

Coordinates are one-hot masks. The affine equations include their constant
in the least bit. We never branch on fresh affine supports during propagation.
"""
from collections import defaultdict

from paying_for_one_hidden_site_on_a_long_forced_parity_path import (
    Reader, State, raw, up,
)


class AffineReader(Reader):
    def __init__(self,n,H):
        self.n,self.H = n,list(H)
        S = raw.links(n,self.H)
        if S is None:
            raise ValueError("paired maximal reading required")
        self._geometry(S)
        self.A = raw.unsplit(n,S)
        self.rank = len(self.A.basis)
        self.support = 0
        for a in self.A.basis:
            self.support |= a>>1
        assert self.support.bit_count()<=self.rank*(self.d+1)
        self.free = self.support.bit_count()-self.rank if self.A.residue(1) else 0

    def initial(self):
        if not self.A.residue(1):
            return
        piv = sorted(((1 << (j-2),a) for j,(a,_) in self.A.pivots.items()))
        free = self.support ^ sum(i for i,_ in piv)
        r = 0
        while True:
            w = r
            for i,a in piv:
                if (a & (2*w+1)).bit_count()&1:
                    w |= i
            yield w
            if r==free:
                break
            r = (r-free)&free

    def step(self,paid=0,fixed=0,value=0):
        assert not self.support&~fixed and not value&~fixed
        assert all((a & (2*value+1)).bit_count()%2==0 for a in self.A.basis)
        return self._requests(paid,fixed,value)

    def _requests(self,paid,fixed,value):
        res = up(self.H,fixed,value)
        if res is None:
            return State("NO",fixed,value,reason="propagation")
        fixed,value = res
        req,adj = defaultdict(list),defaultdict(list)

        def propose(reason,c,features,path=0):
            sites = path & -path
            for h in features:
                sites |= self.blocks[h]&c&~paid
            assert sites
            return State("PAY",fixed,value,
                         tuple(1<<j for j in raw.bits(sites)),reason,path)

        for h,group in self.gates.items():
            pins,edges = [],[]
            for i,b,u,v,e in group:
                if i&fixed:
                    if bool(value&i)!=b:
                        continue
                    assert bool(u&fixed)==bool(v&fixed)
                    if not u&(fixed|paid):
                        edges.append((u,v,e))
                        adj[u].append((v,e))
                        adj[v].append((u,e))
                elif not i&paid and (u|v)&~fixed:
                    pins.append((i,1-b,h))
                    req[i].append((1-b,h))
            if not self.local(self.blocks[h],pins,edges):
                return propose("local",self.blocks[h],[h])
        return self._parities(paid,fixed,value,req,adj,propose)

    def trial(self,k,log=None):
        if log is None:
            log = {}
        log.update(n=self.n,blocks=len(self.blocks),d=self.d,width=self.width,
                   steps=0,depth=0,local=0,path=0,path_size=0,choices=0,
                   rank=self.rank,support=self.support.bit_count(),assignments=0)
        uncertain = False
        for v in self.initial():
            log["assignments"] += 1
            ans,w = self._search(k,log,self.support,v)
            if ans=="YES":
                return ans,w
            uncertain |= ans=="OPEN"
        return ("OPEN" if uncertain else "NO"),None


def public(N,rows,k,d,rank,logs=None):
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job = AffineReader(r.chart.n,raw.corner_list(r))
        except ValueError:
            continue
        if job.d>d or job.rank>rank:
            continue
        trace = {}
        ans,w = job.trial(k,trace)
        if logs is not None:
            logs.append(trace)
        if ans=="NO":
            return ans,None
        if ans=="YES":
            out = r.lift(w)
            assert not raw.values(rows,raw.point(N,out))
            return ans,out
    return "OPEN",None
