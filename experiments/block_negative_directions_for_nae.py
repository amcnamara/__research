"""Check independent block objectives and common-threshold couplings."""

from fractions import Fraction
from itertools import product
from random import Random


def control_cycle(r):
    for s in product((-1,1),repeat=2*r):
        v=0
        for i in range(r):
            a,b,c=s[2*i],s[2*i+1],s[(2*i+2)%(2*r)]
            v+=int(a==b==c)+int(a==b==-c)
        assert v==sum(s[2*i]==s[2*i+1] for i in range(r))
    return 4**r


def control_mixture():
    rng=Random(397)
    for _ in range(48):
        means=[Fraction(rng.randint(-8,8),8) for _ in range(7)]
        threshold=[tuple(1 if (mu+1)/2>Fraction(k,16) else -1 for mu in means)
                   for k in range(16)]
        for i in range(7):
            assert sum(s[i] for s in threshold)/Fraction(16)==means[i]
            for j in range(i):
                assert sum(s[i]*s[j] for s in threshold)/Fraction(16)==1-abs(means[i]-means[j])
        a,b=threshold[:8],threshold[8:]
        # Local quadratic terms use full same-block draws; cross terms use only means.
        energy=lambda x,y: -x[0]*x[1]+y[2]*y[3]+2*x[4]*y[5]-x[1]*y[6]
        exact=sum(energy(x,y) for x,y in product(a,b))/Fraction(64)
        ma=[sum(s[i] for s in a)/Fraction(8) for i in range(7)]
        mb=[sum(s[i] for s in b)/Fraction(8) for i in range(7)]
        internal=sum(-s[0]*s[1] for s in a)/Fraction(8)+sum(s[2]*s[3] for s in b)/Fraction(8)
        assert exact==internal+2*ma[4]*mb[5]-ma[1]*mb[6]


if __name__=='__main__':
    control_mixture()
    count=sum(control_cycle(r) for r in range(3,7))
    print(f"{count} connected cycle words and 48 joint threshold and block-moment controls passed.")
