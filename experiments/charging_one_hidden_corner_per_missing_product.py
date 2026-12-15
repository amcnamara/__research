"""Bisection with one extra unit per missing independent parity product.

The node construction and all midpoint calls are unchanged. Each local
offer now fixes at most two sites of the original problem.
"""
from bisecting_the_residual_implications_of_hidden_parity_gates import ImplicationSearch
from counting_nonlocal_blocks_in_public_parity_search import LocalReader,raw


class Supplemented(ImplicationSearch,LocalReader):
    def offers(self,s):
        if not self.deficit:
            yield from super().offers(s)
            return
        bits = {(i|x)&~s.fixed for a in s.origins
                for i,b,u,v,e in self.gates[a] for x in (u,v)}
        yield from sorted(bits-{0})


def public(N,rows,k,d,logs=None,*,limit=None):
    """Recover the presentation and test increasing allowances together."""
    jobs=[]
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job=Supplemented(r.chart.n,raw.corner_list(r))
        except ValueError:
            continue
        if job.d<=d:
            jobs.append((r,job))
    stop=max((min(q.deficit,q.n) for r,q in jobs),default=0)
    if limit is not None:
        stop=min(stop,limit)
    for j in range(stop+1):
        for r,q in jobs:
            if j>min(q.deficit,q.n):
                continue
            log=dict(rank=q.rank,free=q.free,d=q.d,deficit=q.deficit,extra=j)
            ans,w=q.trial(k+j,log)
            if logs is not None:
                logs.append(log)
            if ans=="NO":
                return ans,None
            if ans=="YES":
                out=r.lift(w)
                assert not raw.values(rows,raw.point(N,out))
                return ans,out
    return "OPEN",None
