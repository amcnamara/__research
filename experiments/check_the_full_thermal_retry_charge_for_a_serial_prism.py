"""Exact grouped transition and renewal costs on the real signed floor coins.

A controlled logical spectrum tests both probe orientations with each real floor
population. It need not be the spectrum of a printed instance.
"""

from collections import Counter
from fractions import Fraction as F
from types import SimpleNamespace

from check_a_late_prism_fork_from_raw_signed_clauses import controls, Tape
from paying_for_blue_fork_search_in_a_serial_prism import powered_pair


class Restart(Exception):
    pass


class FirstTrial(Tape):
    def randrange(self,n):
        size,v=next(self.seq,(None,None))
        if size is None:
            assert n==4
            raise Restart
        assert n==size and 0<=v<n
        return v


def powers(num,width,copies):
    k=4096//width
    while copies:
        take=min(k,copies)
        yield 1<<(width*take), num**take
        copies-=take


def thermal(rule,counts,events,scan,cost,invert):
    num=524643
    D=rule.search.advance
    W=2+sum(counts.values())
    unit=12                     # c=3,t=2
    f=(2*unit*W).bit_length()
    n=80
    assert 2<=f<=n
    length=1<<f
    R=2*n+31
    e=7*R+2-f
    assert 0<e<=4096
    q=F(num,1<<27)**R

    # Both XOR classes have a prescribed number of ground words and
    # two positive gaps with generally unequal numbers in each.
    parts=[]
    for b in (0,1):
        ground=unit*(W if b else 1)
        warm=length//2-ground
        one=warm//(2+b)
        for start,amount,gap in ((0,ground,0),(ground,one,1),(ground+one,warm-one,2)):
            assert amount>0
            parts.append((2*start+(b^invert),amount,gap,b))
    assert sum(a for _,a,_,_ in parts)==length
    # Store just one representative per interval of identical (gap,bit).
    gaps={w:gap for w,_,gap,_ in parts}
    rec=SimpleNamespace(
        unit=unit,law=SimpleNamespace(energy=gaps.__getitem__,floor=0),
        fiber=SimpleNamespace(logical_count=length,probe=(0,invert),
                              uniform_logical=lambda r:r.getrandbits(f)))
    trial=Counter()
    calls=0

    def run(seq,p,answer=None):
        nonlocal calls
        calls+=1
        rng=FirstTrial(seq)
        try:
            out=powered_pair(rule.floor_coin,rec,rng,num,27,R)
        except Restart:
            out=None
        rng.done()
        assert out==answer and p>0
        trial[out]+=p

    def white(seq,p,b):
        for u in (0,1):
            run(seq+[(2,u)],p/2,(u,u^b))

    def require_power(seq,p,width):
        for size,limit in powers(num,width,R):
            run(seq+[(size,limit)],p*F(size-limit,size))
            seq=seq+[(size,limit-1)]
            p*=F(limit,size)
        return seq,p

    # Rejection at the gate preceding the second kind of floor query.
    run([(4,0),(1<<e,1)],F(1,4)*(1-F(1,1<<e)))
    for tape,bit,prob,_,_ in events:
        white([(4,3)]+tape,F(3,4)*prob,bit)
        seq=[(4,0),(1<<e,0)]+tape
        weight=prob/(4<<e)
        if bit:
            run(seq,weight)
            continue
        seq,weight=require_power(seq,weight,20)
        for w,num_words,gap,b in parts:
            path=seq+[(length,w)]
            mass=weight*num_words/length
            if gap==0:
                run(path,mass)
            else:
                if gap==2:
                    path,mass=require_power(path,mass,27)
                white(path,mass,b)

    assert sum(trial.values())==1
    success=1-trial[None]
    assert success>=F(3,4)
    expected=[sum(a*q**gap for _,a,gap,i in parts if b==i) for b in (0,1)]
    for u in (0,1):
        for v in (0,1):
            assert trial[u,v]/success==expected[u^v]/(2*sum(expected))
    factor=F(3*(1<<e)+1,4<<e)/success
    assert factor>=1 and factor<=1+F(1,3<<e)
    assert factor*scan<=F(rule.search.scans,D)
    J=len(counts)
    assert factor*cost<=(1+sum(F(1,i) for i in range(1,J+1)))/D
    return calls


if __name__=="__main__":
    tests=[thermal(*args,b) for args in controls() for b in (0,1)]
    print("probe laws, one-trial intervals",len(tests),sum(tests))
