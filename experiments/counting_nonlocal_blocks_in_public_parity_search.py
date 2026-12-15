"""Pay separately for missing local equations on the original monomial blocks.

No hidden data enter. Each eligible charged pin either moves a whole
endpoint component into the paid region, or only fixes one bit.
"""
from one_initial_affine_support_before_public_parity_search import (
    AffineReader, raw,
)


class LocalReader(AffineReader):
    def __init__(self,n,H):
        super().__init__(n,H)
        dimensions = 0
        for gates in self.gates.values():
            cols = [raw.multiply(n,2*i+1-b,2*(u|v)+e)
                    for i,b,u,v,e in gates]
            row_rank = len(raw.Span(cols).basis)
            top_rank = len(raw.Span(x>>(n+1) for x in cols).basis)
            dimensions += row_rank-top_rank
        self.deficit = dimensions-self.rank
        assert self.deficit>=0

    def step(self,paid=0,fixed=0,value=0):
        assert not value&~fixed
        return self._requests(paid,fixed,value)

    def trial(self,k,log=None,*,missing=None):
        if log is None:
            log = {}
        cap = self.deficit if missing is None else min(self.deficit,missing)
        log.update(rank=self.rank,free=self.free,d=self.d,deficit=self.deficit,
                   n=self.n,blocks=len(self.blocks),missing=cap,
                   steps=0,depth=0,local=0,path=0,path_size=0,
                   pay=0,pin=0,choices=0)
        if not self.A.residue(1):
            return "NO",None

        def visit(paid,fixed,value,spent,pins):
            s = self.step(paid,fixed,value)
            log["steps"] += 1
            log["depth"] = max(log["depth"],spent+pins)
            if s.answer!="PAY":
                return s.answer,(s.value if s.answer=="YES" else None)
            log[s.reason] += 1
            log["path_size"] = max(log["path_size"],s.path.bit_count())
            log["choices"] = max(log["choices"],len(s.choices))
            # Try the pin-only choices first so that the extra operation
            # has a visible trace even where the earlier charge works.
            for mark in (False,True):
                if (spent>=k if mark else pins>=(self.d+1)*cap):
                    continue
                for i in s.choices:
                    if not mark and s.fixed&i:
                        continue
                    log["pay" if mark else "pin"] += 1
                    complete = True
                    for t in (0,1):
                        if s.fixed&i and s.value&i!=i*t:
                            continue
                        verdict,x = yield (paid|self.owner[i] if mark else paid,
                               s.fixed|i,s.value|(i*t),spent+mark,pins+(not mark))
                        if verdict=="YES":
                            return verdict,x
                        if verdict!="NO":
                            complete = False
                    if complete:
                        return "NO",None
            return "OPEN",None

        stack = [visit(0,0,0,0,0)]
        result = None
        while stack:
            try:
                query = stack[-1].send(result)
                stack.append(visit(*query))
                result = None
            except StopIteration as e:
                result = e.value
                stack.pop()
        return result


def public(N,rows,k,d,logs=None,*,limit=None):
    jobs = []
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job = LocalReader(r.chart.n,raw.corner_list(r))
        except ValueError:
            continue
        if job.d<=d:
            jobs.append((r,job))
    maxloss = max((job.deficit for r,job in jobs),default=0)
    if limit is not None:
        maxloss = min(limit,maxloss)
    for t in range(maxloss+1):
        for r,job in jobs:
            if job.deficit<t:
                continue
            trace = {}
            ans,w = job.trial(k,trace,missing=t)
            if logs is not None:
                logs.append(trace)
            if ans=="NO":
                return ans,None
            if ans=="YES":
                out = r.lift(w)
                assert not raw.values(rows,raw.point(N,out))
                return ans,out
    return "OPEN",None
