"""Compare the bounded splitting routine with literal subsets and optimal trees."""
from functools import lru_cache
from itertools import product
from random import Random

from acquiring_a_product_tree_from_the_paired_normal_spaces import (
    acquire_tree,basis,bits,constrained,recover)
from keeping_the_given_pairs_on_restricted_signed_inputs import supplied
from retaining_product_pairs_through_private_linear_pins import evaluate


def score(C):
    def rank(S):
        return len(basis(v for i in bits(S) for v in C[i]))
    full=(1<<len(C))-1
    r=rank(full)
    return [rank(S)+rank(full^S)-r for S in range(1<<len(C))]


def audit(C):
    n=len(C)
    full=(1<<n)-1
    f=score(C)
    @lru_cache(None)
    def exact(S):
        if not S&(S-1):
            return f[S]
        best=n*2
        A=(S-1)&S
        while A:
            best=min(best,max(exact(A),exact(S^A)))
            A=(A-1)&S
        return max(best,f[S])

    def width(T):
        if type(T) is int:
            return 1<<T,f[1<<T]
        A,a=width(T[0])
        B,b=width(T[1])
        assert not A&B
        return A|B,max(a,b,f[A|B])

    c=max(f[1<<i] for i in range(n))
    w=exact(full)
    tried=[]
    for k in range(w+1):
        T=acquire_tree(C,k)
        if T is None:
            assert w>k
            tried.append(None)
        else:
            mask,b=width(T)
            assert mask==full and w<=b<=3*k+c
            tried.append(b)
    return w,tried


def minima():
    rng=Random(179)
    checks=0
    for n in range(2,8):
        for j in range(6):
            C=[tuple(rng.getrandbits(n) for _ in range(2)) for i in range(n)]
            f=score(C)
            mask=(1<<n)-1
            for t in product(range(3),repeat=n):
                L,R=(sum(1<<i for i,x in enumerate(t) if x==v) for v in (1,2))
                Z=constrained(f.__getitem__,mask,L,R)
                assert Z&L==L and Z&R==0
                assert f[Z]==min(u for S,u in enumerate(f) if S&L==L and not S&R)
                checks+=1
    print("all constrained minima",checks)


def trees():
    rng=Random(3767)
    tries=0
    for n in range(2,10):
        for j in range(20):
            C=[tuple(rng.getrandbits(j%(n+1)) for _ in range(2)) for i in range(n)]
            tries+=len(audit(C)[1])
    print('optimal comparisons',tries)
    n=14
    rng=Random(738)
    C=[tuple(rng.getrandbits(n) for _ in range(2)) for i in range(n)]
    log=[]
    assert acquire_tree(C,2,log) is None
    lower=min(v for i,v in enumerate(score(C)) if n<=3*i.bit_count()<=2*n)
    assert lower>2 and log[-1][-1] is None
    print("hard lower",lower,"rejection",log)
    n,P,E,_=supplied(4,4)
    Random(37).shuffle(P)
    log=[]
    trace=[]
    tag,Y=recover(n,P,E,2,log=log,trace=trace)
    assert tag=='verified' and log and log[-1][-1] is not None
    x=Y[0]
    assert not any(evaluate(f,x) for f in E)
    assert not any(evaluate(a,x) and evaluate(b,x) for a,b in P)
    print('shuffled',n,len(P),x,'nontrivial splits',[(b,c,d) for _,b,c,d in log],
          'width',max(t[1] for t in trace),'states',max(t[2] for t in trace))


if __name__=="__main__":
    minima()
    trees()
