"""Deterministic cap check for the clean extractor on a unique source."""
from fractions import Fraction as F
from math import lcm

from undoing_a_slow_reader_on_the_forced_history_distribution import (
    HashBody, MASKS, code, counts, rows, signs,
)


def timing(delta,B,T):
    # An adversary chosen for THIS cap. Conditional law on a live seed.
    later = min(delta,F(B-1,T))
    # (time, score relative to the true sign, mass)
    law = [(T+1,1,later),(1,1,delta-later),
           (1,1,(1-delta)/2),(1,-1,(1-delta)/2)]
    assert all(p>=0 for _,_,p in law) and sum(p for _,_,p in law)==1
    assert sum(time*p for time,_,p in law)<=B
    assert sum(s*p for _,s,p in law)==delta
    retained = sum(s*p for time,s,p in law if time<=T)
    assert retained==max(0,delta-F(B-1,T))
    return law,retained


def run():
    p = HashBody(3,rows((0,)))
    assert [x for x in range(8) if p.verified(x)]==[0]
    freq = counts((0,))[(0,)]
    assert freq==F(1279,2048)
    delta,B = F(1,4),17
    H = signs(MASKS)
    results = {}
    for T in range(1,1025):
        law,retained = timing(delta,B,T)
        results[T] = freq*retained**2/T
        if T in (1,64,65,191,192,193,272,1024):
            # Integer multiplicities after averaging the fair fallback in
            # the clean amplitude. Timed-out paths have mean sign zero.
            m = lcm(*(p.denominator for _,_,p in law))
            path = H[code(0)]*sum(s*int(m*w) for t,s,w in law if t<=T)
            spectrum = H@path
            ok = [(i,F(int(b),m*MASKS)) for i,b in enumerate(spectrum) if b]
            assert ok==([(1,retained)] if retained else [])
            for i,_ in ok:
                assert p.field.unpack(i,p.t)==[0]
            # Dead seeds have independent fair outputs, hence no clean mass.
            assert freq*sum(a*a for _,a in ok)==results[T]*T
            print("cap",T,"conditional amplitude",retained,"per tick",results[T])
    best = max(results.values())
    assert [T for T in results if results[T]==best]==[192]
    assert best==freq*4*delta**3/(27*(B-1))
    print("live",freq,"peak/old",best/results[272])


if __name__=="__main__":
    run()
