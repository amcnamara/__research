"""Group gates by connected components of their quadratic monomials.

The only inputs are a maximal paired list and a deletion budget, or the
ambient bits and mixed rows instead of that list. A guess fixes a single
site and moves its entire endpoint component to the paid region.
"""
from collections import defaultdict
from dataclasses import dataclass

import affine_projections_before_selecting_hidden_parity_defaults as raw


def up(rows,fixed,value):
    while True:
        prev = fixed
        for m,b in rows:
            if (value^b)&m&fixed:
                continue
            tail = m&~fixed
            if not tail:
                return None
            if tail.bit_count()==1:
                fixed |= tail
                value |= tail&~b
        if prev==fixed:
            return fixed,value


def greedy(rows,n,fixed,value):
    # Only a successful word is conclusive from this subroutine.
    for j in range(n):
        i = 1<<j
        if i&fixed:
            continue
        step = up(rows,fixed|i,value)
        if step is None:
            step = up(rows,fixed|i,value|i)
        if step is None:
            return None
        fixed,value = step
    return value if all(value&m!=b for m,b in rows) else None


@dataclass
class State:
    answer: str
    fixed: int
    value: int
    choices: tuple = ()
    reason: str = ""
    path: int = 0


class Reader:
    def __init__(self,n,H):
        self.n,self.H = n,list(H)
        S = raw.links(n,self.H)
        if S is None or raw.unsplit(n,S).basis:
            raise ValueError("the zero-affine paired reading is required")
        self._geometry(S)

    def _geometry(self,S):
        self.parts = raw.parts(S)
        self.owner = {1<<j:c for c in self.parts for j in raw.bits(c)}
        self.width = max(((c&sum(S)).bit_count() for c in self.parts),default=0)
        self.blocks = {}
        gates,by_column = [],{}
        for i,arms in S.items():
            for b,arm in enumerate(arms):
                for f in arm:
                    m,e = f>>1,f&1
                    u = m&-m
                    v = m^u
                    l,r = i|u,i|v
                    union = by_column.get(l,{l}) | by_column.get(r,{r})
                    for a in union:
                        by_column[a] = union
                    gates.append((i,b,u,v,e,l))
        self.d = max(map(len,by_column.values()),default=0)
        group = defaultdict(list)
        for i,b,u,v,e,l in gates:
            index = min(by_column[l])
            group[index].append((i,b,u,v,e))
            self.blocks[index] = self.blocks.get(index,0)|i|u|v
        self.gates = group

    @staticmethod
    def local(c,pins,edges):
        # Check a single block in one unpaid component.
        support = 0
        for i,_,_ in pins:
            support |= i
        for i,j,e in edges:
            support |= i|j
        if not support:
            return True
        assert not support&~c
        bits = [1<<j for j in raw.bits(support)]
        index = {x:1<<j for j,x in enumerate(bits)}
        eq = [2*index[i]+b for i,b,_ in pins]
        eq.extend(2*(index[i]|index[j])+e for i,j,e in edges)
        return raw.solve(len(bits),eq) is not None

    def step(self,paid=0,fixed=0,value=0):
        assert not fixed&~paid and not value&~fixed
        res = up([(m,b) for m,b in self.H if not m&~paid],fixed,value)
        if res is None:
            return State("NO",fixed,value,reason="paid contradiction")
        fixed,value = res
        req,adj = defaultdict(list),defaultdict(list)

        def propose(reason,c,features,path=0):
            sites = 0
            for h in features:
                sites |= c&self.blocks[h]
            if path:
                sites |= path & -path
            return State("PAY",fixed,value,
                         tuple(1<<j for j in raw.bits(sites)),reason,path)

        for h,group in self.gates.items():
            requests,edges = defaultdict(list),defaultdict(list)
            for i,b,u,v,e in group:
                if not i&paid:
                    c = self.owner[i]
                    requests[c].append((i,1-b,h))
                    req[i].append((1-b,h))
                elif i&fixed and bool(value&i)==b and not u&paid:
                    c = self.owner[u]
                    edges[c].append((u,v,e))
                    adj[u].append((v,e))
                    adj[v].append((u,e))
            for c in requests.keys() | edges.keys():
                if not self.local(c,requests[c],edges[c]):
                    return propose("local",c,[h])

        return self._parities(paid,fixed,value,req,adj,propose)

    def _parities(self,paid,fixed,value,req,adj,propose):
        # Parity offsets in the equality graph, ignoring every disabling
        # request until after the graph components have been computed.
        seen = word = 0
        for c in self.parts:
            if c&paid:
                continue
            for j in raw.bits(c):
                root = 1<<j
                if (seen|fixed)&root:
                    continue
                component = root
                stack = [root]
                base = 0
                demands = {}
                while stack:
                    i = stack.pop()
                    a = int(bool(i&base))
                    for t,h in req[i]:
                        demands[t^a] = h
                    for v,e in adj[i]:
                        if component&v:
                            if bool(v&base)!=(a^e):
                                return State("NO",fixed,value,reason="odd equality cycle")
                        else:
                            component |= v
                            base |= v*(a^e)
                            stack.append(v)
                if len(demands)>1:
                    return propose("path",c,demands.values(),component)
                seen |= component
                word |= (component^base) if 1 in demands else base
        full = greedy(self.H,self.n,fixed|seen,value|word)
        if full is None:
            return State("OPEN",fixed,value,reason="unverified filling")
        return State("YES",(1<<self.n)-1,full)

    def trial(self,k,log=None):
        if log is None:
            log = {}
        log.update(n=self.n,blocks=len(self.blocks),d=self.d,width=self.width,
                   steps=0,depth=0,local=0,path=0,path_size=0,choices=0)

        return self._search(k,log,0,0)

    def _search(self,k,log,initial_fixed,initial_value):
        def visit(paid,fixed,value,depth):
            s = self.step(paid,fixed,value)
            log["steps"] += 1
            log["depth"] = max(log["depth"],depth)
            if s.answer!="PAY":
                return s.answer,(s.value if s.answer=="YES" else None)
            log[s.reason] += 1
            log["path_size"] = max(log["path_size"],s.path.bit_count())
            log["choices"] = max(log["choices"],len(s.choices))
            if depth>=k:
                return "OPEN",None
            for i in s.choices:
                # One guess has to make progress on both of its branches.
                complete = True
                for b in (0,1):
                    if s.fixed&i and s.value&i!=i*b:
                        continue
                    verdict,x = visit(paid|self.owner[i],s.fixed|i,s.value|(i*b),depth+1)
                    if verdict=="YES":
                        return verdict,x
                    if verdict!="NO":
                        complete = False
                if complete:
                    return "NO",None
            return "OPEN",None

        return visit(0,initial_fixed,initial_value,0)


def public(N,rows,k,d,logs=None):
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job = Reader(r.chart.n,raw.corner_list(r))
        except ValueError:
            continue
        if job.d>d:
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
