"""One endpoint component may contain two hidden deletions.

Give public() the physical rows only. PairReader takes the maximal
paired reading. paid, fixed and values are site masks. The extra
choice can be spent at most once in any recursion path.
"""
from one_initial_affine_support_before_public_parity_search import (
    AffineReader, raw, up,
)


class PairReader(AffineReader):
    def __init__(self,n,H):
        super().__init__(n,H)
        if self.rank:
            raise ValueError("nonzero affine rank")

    def options(self,s,paid):
        # Pairs targeted from an unresolved conflict, an entire
        # equality component, or an ignored free paid selector.
        focus = paid | s.path
        for i in s.choices:
            focus |= i
        scored = {}
        for group in self.gates.values():
            for i,b,u,v,e in group:
                if i & focus & ~s.fixed and not u&paid and (u|v)&~s.fixed:
                    scored[u|v] = scored.get(u|v,0)+1
        # The first site's propagated value can pay for a deletion
        # at some other place along a forced path.
        for i in s.choices:
            for j in raw.bits(self.owner[i]^i):
                scored.setdefault(i | (1<<j),0)
        return sorted(scored,key=lambda m:(-scored[m],m))

    @staticmethod
    def settings(s,m):
        todo = m & ~s.fixed
        a = 0
        while True:
            yield s.value|a
            if a==todo:
                return
            a = (a-todo)&todo

    def trial(self,k,log=None,*,pairs=True):
        if log is None:
            log = {}
        log.update(steps=0,depth=0,local=0,path=0,open=0,
                   double=0,single=0,offers=0,max_path=0,max_singles=0)

        def visit(paid,fixed,value,left,extra):
            s = self.step(paid,fixed,value)
            log['steps'] += 1
            log['depth'] = max(log['depth'],k-left)
            if s.answer in ('YES','NO'):
                return s.answer,(s.value if s.answer=='YES' else None)
            log[s.reason if s.answer=='PAY' else 'open'] += 1
            log['max_path'] = max(log['max_path'],s.path.bit_count())
            log['max_singles'] = max(log['max_singles'],len(s.choices))
            if not left:
                return 'OPEN',None
            doubles = self.options(s,paid) if extra and left>=2 else []
            log['offers'] = max(log['offers'],len(doubles))
            for m in [*doubles,*s.choices]:
                price = m.bit_count()
                log['single' if price==1 else 'double'] += 1
                c = self.owner[m & -m]
                assert not c&paid and not m&~c
                complete = True
                for a in self.settings(s,m):
                    result,x = yield (paid|c,s.fixed|m,a,
                                      left-price,extra and price==1)
                    if result=='YES':
                        return result,x
                    if result!='NO':
                        complete = False
                if complete:
                    return 'NO',None
            return 'OPEN',None

        stack = [visit(0,0,0,k,pairs)]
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


def public(N,rows,k,d,logs=None):
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job = PairReader(r.chart.n,raw.corner_list(r))
        except ValueError:
            continue
        if job.d>d:
            continue
        log = {}
        ans,w = job.trial(k,log)
        if logs is not None:
            logs.append(log)
        if ans=='NO':
            return ans,None
        if ans=='YES':
            out = r.lift(w)
            assert not raw.values(rows,raw.point(N,out))
            return ans,out
    return 'OPEN',None
