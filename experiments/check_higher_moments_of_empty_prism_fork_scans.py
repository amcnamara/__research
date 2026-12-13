"""Force the public decision-only sampler to reach its first core after half the scans."""

from fractions import Fraction
from itertools import product

from paying_for_blue_fork_search_in_a_serial_prism import PaidForks
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard


def test(b):
    rows = SixGuard.compile(b,[(1,)]).clauses
    assert rows == SixGuard.compile(1,[(1,)],extra=b-1).clauses
    rule = PaidForks(rows,decision=True)
    q = rule.search
    assert len(rule.p.names)==48*b+20
    assert q.scans==1<<b and q.occurrences==1 and q.advance==2*q.scans
    witnessed=[]
    original=q.masks

    def track():
        for m in original():
            witnessed.append(tuple(m[x] for x in q.pins))
            yield m

    class FirstReplacement:
        def __init__(self):
            self.calls=[]
        def randrange(self,n):
            self.calls.append(n)
            return 0

    q.masks=track
    rng=FirstReplacement()
    assert rule.floor_coin(rng)==1
    assert len(rng.calls)==2 and rng.calls[0]==3+2*q.scans and rng.calls[1]>rng.calls[0]
    assert witnessed[:-1]==[(0,*s) for s in product((0,1),repeat=b-1)]
    assert witnessed[-1]==(1,)+(0,)*(b-1)
    empty=len(witnessed)-1
    floor_second=Fraction(empty**2,rng.calls[0])
    print("forks, empty, first replacement denominator, floor second-moment lower",
          b, empty, rng.calls[-1], floor_second)


if __name__=="__main__":
    for b in (1,3,6,10,13):
        test(b)
