"""Integer checks of ordinary and one-coordinate-biased within-parity naming."""

from fractions import Fraction as F
from functools import cache
from math import comb


@cache
def fair_bank_price(width, left, right, parity):
    """The inactive fair coordinates also contribute to the prescribed parity."""
    unused = width-left-right
    assert unused>=0
    numerator = 0
    for a in range(left+1):
        for b in range(right+1):
            odd = parity^(a+b)%2
            completions = 1<<(unused-1) if unused else int(odd==0)
            numerator += min(a,b)*comb(left,a)*comb(right,b)*completions
    return F(numerator,1<<(width-1))


def pair_table(arms):
    """Condition on one whole false-literal mask in each parity class."""
    n = sum(arms)
    totals = [[F(0),F(0)] for _ in range(2)]
    extrema = [[F(0),F(0)] for _ in range(2)]
    for i in range(arms[0]+1):
        for j in range(arms[1]+1):
            ways = comb(arms[0],i)*comb(arms[1],j)
            row = [fair_bank_price(n,i,j,s) for s in (0,1)]
            t = (i+j)%2
            for s in (0,1):
                totals[t][s] += ways*row[s]
            extrema[t][0] += ways*min(row)
            extrema[t][1] += ways*max(row)
            assert (row[0]!=row[1]) == (i+j==n)
    size = 1<<(n-1)
    return (tuple(tuple(v/size for v in row) for row in totals),
            tuple(tuple(v/size for v in row) for row in extrema))


def independent_bank_price(a,b):
    return F(sum(min(i,j)*comb(a,i)*comb(b,j)*3**(a+b-i-j)
                 for i in range(a+1) for j in range(b+1)),4**(a+b))


MU = independent_bank_price(15,15)
NU = independent_bank_price(14,15)
C = F(comb(28,14),4**30)
HIGH = MU+3*C
TOUCHED = NU+2*C
CUTOFF = F(45,16)


def margin(r,effective_denominator):
    """A selected independent set covers 5R stars per vertex."""
    return CUTOFF-HIGH+(HIGH-TOUCHED)*10*r/(effective_denominator*(7*r+6))


def exact_controls():
    assert (16*HIGH-45)*4**30==85228883805281280
    assert (HIGH-TOUCHED)*4**30==131601329038838464
    table, extrema = pair_table((15,15))
    assert table==((HIGH,MU-C),(MU-C,MU-C))
    assert extrema==((MU-C,HIGH),(MU-C,MU-C))
    for arms in ((14,15),(15,14)):
        tab, bounds = pair_table(arms)
        # The dropped pin determines the full pin parity and leaves the
        # twenty-nine retained pin bits independent for BOTH original parities.
        assert tuple((tab[0][s]+tab[1][s])/2 for s in (0,1))==(NU+2*C,NU-2*C)
        assert tuple((bounds[0][s]+bounds[1][s])/2 for s in (0,1))==(NU-2*C,NU+2*C)
    assert MU-C>CUTOFF+F(2,512)
    for h,first in ((19,1),(34,23),(35,103),(16,1),(32,9)):
        assert margin(first,h)>0
        if first>1:
            assert margin(first-1,h)<=0
        assert 160*(HIGH-TOUCHED)>h*7*(16*HIGH-45)
        print('Effective denominator, first integral R, margin at first R',h,first,float(margin(first,h)))
    # Exact logarithm comparisons: D_2(Bern(a/b)||fair)/4 < 1/target.
    for a,b,target in ((5,8,87),(9,16,350)):
        exponentiated = F(2**b*a**a*(b-a)**(b-a),b**b)
        assert exponentiated**target<2**(4*b)
    # Independent generation of the one-site projection, including every
    # possible assignment at small widths. Its preimage size is exactly two.
    checks = 0
    for width in range(2,10):
        for site in range(width):
            partner = (site+1)%width
            for wanted in (0,1):
                for parity in (0,1):
                    words = [w for w in range(1<<width) if w.bit_count()%2==parity]
                    projected = [w if (w>>site)&1==wanted else w^(1<<site)^(1<<partner) for w in words]
                    counts = {w:0 for w in words if (w>>site)&1==wanted}
                    for w in projected:
                        counts[w] += 1
                    assert set(counts.values())=={2}
                    checks += len(words)
    print('Two exact envelope prices, common reduced character, parity-preserving map checks',
          MU,NU,2*C,checks)


if __name__=='__main__':
    exact_controls()
