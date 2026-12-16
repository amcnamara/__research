"""Individual gates determine the exposed positions. All other low
values are averaged *before* identifying equal mask profiles.

Use the actual eight addresses, high index chart and step count in
reading_a_free_suffix_after_the_hidden_odd_powers.py. Here the low
values at a point are averaged under the growing law, not estimated
from the four suffixes of the reduced printed control.
"""
from itertools import product
from math import prod, comb, perm
from fractions import Fraction as Q
from random import Random

from reading_a_free_suffix_after_the_hidden_odd_powers import (
    X, generator, high, chord, parity,
)


def moment():
    """Compare a vector output test to the independent fourth moment.
    Erasing the cubic half leaves genuine affine dependencies of size 4.
    """
    H = generator()
    lists = [high(H,x) for x in X]
    tables = []
    taps = 0b01110111
    for z,S in enumerate(lists):
        vals = []
        for new in range(4):
            v = 0
            for low in product(range(2),repeat=4):
                full = [2*u+b for u,b in zip([new]+S[1:],low)]
                if len(set(full))==4:
                    v += (-1)**(parity(taps&chord(full))^(z&1))
            vals.append(v)
        tables.append([4*y-sum(vals) for y in vals])
    squares = [sum(v*v for v in line)//4 for line in tables]
    independent = sum(sum(v**4 for v in line)//4 for line in tables)
    independent += 6*sum(v*sum(squares[:i]) for i,v in enumerate(squares))

    def evaluate(width):
        outputs = [tuple(parity(u&(2*x+1)) for x in X) for u in range(1<<width)]
        values = [sum(F[i+2*j] for F,i,j in zip(tables,A,B)) for A in outputs for B in outputs]
        return Q(sum(x**4 for x in values),len(values))

    assert all(sum(y*y for y in line)%4==0 and sum(y**4 for y in line)%4==0
               for line in tables)
    assert evaluate(7)==independent
    print("moments",independent,evaluate(7),evaluate(4))
    assert evaluate(4)!=independent


def controls():
    H = generator()
    U = 34
    V = 255^U
    sites = [i for i in range(256) if not i&V]
    masks = [i for i in range(256) if not i&U]
    def profile(P):
        return tuple((P&(3<<(2*i))).bit_count() for i in range(4))

    def signs(z,a,hits):
        # Permutations fixing the inspected values 1 and 5 must
        # preserve this function, even with the complete address.
        selector = sum((i+1)*v for i,v in enumerate(hits) if v>=0)
        return (-1)**parity((a^z^selector)&19) if selector else 1

    actions = []
    for z,x in enumerate(X):
        for low in product(range(2),repeat=4):
            full = [2*i+b for i,b in zip(high(H,x),low)]
            if len(set(full))==4:
                delta = chord(full)
                hits = [v if U>>v&1 else -1 for v in full]
                actions.append((z,delta,hits,low[0]))
    print("distinct",len(actions),"weight",Q(8**4,perm(8,4)))
    assert len(set(map(profile,masks)))==36

    def tests(leak):
        failures = 0
        for z in range(8):
            for a,u in product(sites,repeat=2):
                found = {}
                for P in masks:
                    f = sum(signs(z,a,hits)*(-1)**(parity(P&delta)^(first and leak and u!=0))
                            for j,delta,hits,first in actions if j==z and delta&U==u)
                    failures += found.setdefault(profile(P),f)!=f
        return failures
    good,bad = tests(False),tests(True)
    print("orbit",8*16*64,good,bad)
    assert good==0 and bad>0
    weights = {(a,u,P):sum(signs(z,a,hits)*(-1)**parity(P&delta)
                           for z,delta,hits,_ in actions if delta&U==u)
               for a,u,P in product(sites,sites,masks)}
    rng = Random(884)
    cells = [1<<i|1<<j for i in range(8) for j in range(i+1)]
    for _ in range(40):
        chosen = [R for R in cells if rng.getrandbits(1)]
        f = [(-1)**sum(x&R==R for R in chosen) for x in range(256)]
        g = {(a,P):sum(f[a|x]*(-1)**parity(x&P) for x in masks)
             for a in sites for P in masks}
        assert all(sum(g[a,P]**2 for P in masks)==64**2 for a in sites)
        left = sum(signs(z,x&U,hits)*f[x]*f[x^delta]
                   for z,delta,hits,_ in actions for x in range(256))
        right = sum(weights[a,u,P]*g[a,P]*g[a^u,P] for a,u,P in weights)
        assert 64*left==right


def arithmetic():
    """First-order margins for the two visibility tests, c=1/2 or 1.
    Integer bounds for every sign. No 2^k-sized formula here.
    """
    for c,bden in ((1,2),(1,1)):
        for k in (128,256,512,1024):
            b = (2*c*k)//bden
            d = 1<<(k*k-1).bit_length()
            r = 2*k
            # A smaller finite high alphabet. Indexed by size, not a layout change.
            M = 16*k
            L = d//M
            T = 1<<(((k*bden)//(8*(bden+c))).bit_length()-1)
            if T<4:
                continue
            assert b*T//2<=d//8 and 2*T.bit_length()<b
            assert L>=2 and M*L==d
            fail = Q(0)
            for j in range(1,4):
                fail += Q(comb(1<<b,j)*prod(range(1,r*j,2)),M**(k*j))
            occupied = Q((1<<b)*comb(M,k),16**(2*k))
            full = Q(perm(d,r),d**r)
            assert full>Q(1,8)
            # Record the conservative failure bound even when vacuous.
            def bits(x):
                return x.numerator.bit_length()-x.denominator.bit_length()+1
            print("parameters",k,b,d,M,L,T,bits(fail),bits(occupied),flush=True)


if __name__=="__main__":
    moment()
    controls()
    arithmetic()
