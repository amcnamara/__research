"""Execute the actual request generator on a symbolic tape, including every retry."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import ceil, prod

from mixed_signed_prism_block_ratios import condition
from subcritical_draws_on_reversed_prism_activities import BranchKernel


class Branch(Exception):
    """Explore both possible replies on the next tape interval."""


class Retry(Exception):
    """Return to the fresh-start state of the same generator."""


class Work:
    calls = 0
    trials = 0

    @property
    def products(self):
        return self.trials

    @products.setter
    def products(self,n):
        self.trials = n
        if n==2:
            raise Retry


class Interval:
    """Exact uniform range, narrowed on each comparison to the same integer."""
    def __init__(self,n,tape):
        self.start,self.end,self.tape = 0,n,tape

    def __lt__(self,x):
        stop = min(self.end,max(self.start,ceil(x)))
        result = self.tape.event(F(stop-self.start,self.end-self.start))
        if result:
            self.end=stop
        else:
            self.start=stop
        return result

    def __ge__(self,x):
        return not self<x


class Tape:
    def __init__(self,path):
        self.path = iter(path)

    def event(self,p):
        assert 0<=p<=1
        if p==0 or p==1:
            return bool(p)
        b = next(self.path,None)
        if b is None:
            raise Branch(p)
        return b

    def randrange(self,n):
        assert n>0
        return Interval(n,self)


def joint(active,pairs):
    """Enumerate every residual spin assignment, independently of the conditional recursion."""
    values = {}
    for bits in product((0,1),repeat=len(active)):
        z = dict(zip(active,bits,strict=True))
        mass = prod(active[x] for x in active if z[x])
        for v in active:
            for u,t in pairs[v].items():
                if u in z and v<u:
                    mass *= t[2*z[v]+z[u]]/t[0]
        if mass:
            values[bits] = F(mass)
    return values


def audit(kernel,stats):
    pairs = kernel.pairs

    @cache
    def request(v,items):
        active = dict(items)
        mu = active[v]
        lottery = [((),F(1))]
        ending = Counter()
        calls = F(0)
        while lottery:
            path,weight = lottery.pop()
            tape = Tape(path)
            work = Work()
            operation = kernel.request(v,active.copy(),pairs,tape,work)
            reply = None
            children = 0
            try:
                while True:
                    u,env = operation.send(reply)
                    assert set(env)==set(active)-{v} and env[u]<=1
                    assert all(0<=p<=active[j] for j,p in env.items())
                    children += 1
                    reply = tape.event(request(u,tuple(env.items())))
            except Branch as split:
                p, = split.args
                lottery.extend(((path+(True,),weight*p),(path+(False,),weight*(1-p))))
                continue
            except Retry:
                result = "again"
            except StopIteration as result_bit:
                result = result_bit.value
            assert work.calls==1 and next(tape.path,None) is None
            ending[result] += weight
            calls += children*weight
            stats['trial leaves'] += 1
        assert sum(ending.values())==1 and ending["again"]<1
        normal = F(ending[True],1-ending["again"])
        offspring = calls/(1-ending["again"])
        assert offspring <= (F(92,100) if mu<=1 else F(138,100))
        exact = joint(active,pairs)
        j = list(active).index(v)
        assert normal*mu*sum(exact.values()) == (1+mu)*sum(w for word,w in exact.items() if word[j])
        stats['requests'] += 1
        stats['restarting states'] += int(ending["again"]>0)
        stats['zero activities'] += int(not mu)
        stats['max offspring'] = max(stats['max offspring'],offspring)
        return normal

    def leaves(active,history,probability):
        if not active:
            yield history,probability
            return
        v = next(iter(active))
        p = request(v,tuple(active.items()))*active[v]/(1+active[v])
        for bit,w in enumerate((1-p,p)):
            if w:
                env = active.copy()
                assert condition(v,bit,env,pairs)>0
                yield from leaves(env,history+(bit,),probability*w)

    path = dict(leaves(kernel.active,(),F(1)))
    values = joint(kernel.active,pairs)
    assert path == {word:w/sum(values.values()) for word,w in values.items()}
    stats['output words'] += len(path)
    return path


def cases():
    stats = Counter()
    # Different endpoint order, a forbidden pair, and both reversed parallel orientations.
    edges = [(0,1,(10,3,5,2)),(2,1,(7,2,3,0)),(0,2,(2,1,1,1))]
    for order in permutations(range(3)):
        for reversed_pair in (False,True):
            more = [(1,0,(6,2,3,2))] if reversed_pair else []
            for acts in ((2,2,2),(0,2,1),(F(7,4),F(8,5),F(1,10)),(2,1,0)):
                w = {i:(1,acts[i]) for i in order}
                for edges2 in (edges+more,(edges+more)[::-1]):
                    kernel = BranchKernel(w,edges2)
                    result = audit(kernel,stats)
                    exact = Counter()
                    for word in product((0,1),repeat=3):
                        z = dict(zip(order,word,strict=True))
                        mass = prod(w[i][z[i]] for i in w)
                        mass *= prod(t[2*z[i]+z[j]] for i,j,t in edges2)
                        if mass:
                            exact[word] = F(mass)
                    assert result == {bits:w/exact.total() for bits,w in exact.items()}
                    assert kernel.scale*sum(joint(kernel.active,kernel.pairs).values())==exact.total()
                    stats['models'] += 1
    print("exact generator paths",stats,flush=True)


if __name__=="__main__":
    cases()
