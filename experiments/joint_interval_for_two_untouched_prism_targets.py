"""Two further rational inequalities for a degree-five vertex with unit activity."""
from fractions import Fraction as F

from six_contacts_with_an_untouched_closed_prism_endpoint import HULL,upper_chain
from vacancy_intervals_with_an_untouched_prism_endpoint import (
    B,D,P,Q,R,SCALE,Z,certify_box,layers,unit_layers)

U=F(923,1000)
S=F(1,20)
K=F(16311,10000)**7
WIDTH=F(4982,10000)
SECOND=1<<20

# Vacancy corners after q <= 9p-4. Add the missing-child value at (1,1).
MID=(4+B)/(9-D)
CHILD=((F(1,2),F(1,2)),(MID,9*MID-4),(P,Q),(F(1),F(1)))
ODDS=tuple(upper_chain(layers(CHILD,5)))
LAST=(U+Z-1)/(Z-S)
VACANCIES=CHILD[:-1]+((LAST,U+S*LAST),((F(32,33)-U)/S,F(32,33)))


def cap(chain,a,b):
    """Certify 1/(1+l) <= a/(1+u) + b along an odds segment."""
    def margin(l,u):
        return (a+b*(1+u))*(1+l)-(1+u)
    assert a>0
    for (l,u),(L,V) in zip(chain,chain[1:]):
        assert l<L and u<=V
        c=margin(l,u)
        e=margin(L,V)
        r=b*(L-l)*(V-u)
        s=e-c-r
        assert c>=0 and e>=0
        if r>0 and 0 < -s < 2*r:
            assert s*s<=4*r*c


def verify():
    unit_layers()
    cap(HULL,F(9),F(-4))
    assert HULL[0][0]==ODDS[0][0]==F(1,32)
    assert HULL[-1]==ODDS[-1]==(1,1)
    assert 9>D>1>Z>S>0
    for i,(p,q) in enumerate(CHILD):
        assert q==min(9*p-4,D*p+B,1-Z+Z*p)
        assert not i or p>CHILD[i-1][0]
    cap(ODDS,S,U)
    for i,(p,q) in enumerate(VACANCIES):
        assert q==min(9*p-4,D*p+B,1-Z+Z*p,U+S*p,F(32,33))
        assert not i or p>VACANCIES[i-1][0]
    # Before first root rounding c/M lies between 2^(-7/2) and 2^(7/2).
    # Even rounded down it exceeds 1/12. The geometric row multiplier
    # is at least another half, before a second root rounding.
    assert (F(1,12)+F(1,SCALE))**2<F(1,128)
    r=R**7*F(SCALE+12,SCALE-12)**2*F(SECOND+24,SECOND-24)**2
    assert r<K and WIDTH/2+F(2,1<<24)<F(2492,10000)
    tests=certify_box(VACANCIES,ODDS,K,WIDTH)
    print("movement caps on odds segments",len(HULL)-1,len(ODDS)-1)
    print("weight spread incl rounding",float(r),"<",float(K))
    print("rows, quadratic comparisons, width",*tests,WIDTH)


if __name__=="__main__":
    verify()
