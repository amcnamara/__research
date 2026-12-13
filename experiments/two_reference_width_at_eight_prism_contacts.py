"""Rational interval certificates for vacant-weight and total-weight estimates."""
from fractions import Fraction as F

from intersecting_closed_prism_probabilities_at_eight_contacts import K,SWITCH,WIDTH
from joint_interval_for_two_untouched_prism_targets import ODDS,verify as seven
from vacancy_intervals_with_an_untouched_prism_endpoint import R,SCALE


def compare(rows,low,high):
    """A row means q-r and t*(s-r), up to a common positive factor."""
    tests=0
    minimum=F(1)
    for q,s,t in rows:
        assert q<s and t>0
        for f,g,v in rows:
            left,right=max(s,low),min(f,high)
            if left>=right:
                continue
            # Need K*t*(r-s)/(r-q) <= v*(g-r)/(f-r).
            a=K*t-v
            b=v*(g+q)-K*t*(f+s)
            c=K*t*f*s-v*q*g
            value=min(a*r*r+b*r+c for r in (left,right))
            if a>0 and 2*a*left<-b<2*a*right:
                value=min(value,c-b*b/(4*a))
            assert value>=0
            minimum=min(minimum,value)
            tests+=1
    return len(rows),tests,minimum


def full(k):
    # For each odds segment u=a*l+b the lower boundary for p is
    # p=q/(a+c*q) with q=1/(1+2*l), c=1+2*b-a.
    rows=[]
    for (l,u),(L,U) in zip(ODDS,ODDS[1:]):
        a=(U-u)/(L-l)
        c=1+2*(u-a*l)-a
        q,Q=1/(1+2*l),1/(1+2*L)
        assert Q<q and a>0 and min(a+c*Q,a+c*q)>0
        if c>=0:
            rows.extend((f,f/(a+c*f)+WIDTH,F(1)) for f in (q,Q))
        else:
            for j in range(k):
                left=Q+(q-Q)*j/k
                right=Q+(q-Q)*(j+1)/k
                mid=(left+right)/2
                for f in (left,right):
                    tangent=mid/(a+c*mid)+(f-mid)*a/(a+c*mid)**2
                    rows.append((f,tangent+WIDTH,F(1)))
    return rows


def vacant():
    return [(1/(1+2*l),1/(1+2*u)+WIDTH,(1+2*u)/(1+2*l)) for l,u in ODDS]


def single_failures():
    # Two-row witnesses for each separate relaxed interval, without a
    # claim that the simultaneous extremes occur on a single graph.
    for total,i,j,m in [(False,0,2,F(2,5)),(True,2,7,F(3,100))]:
        l,u=ODDS[i]
        L,U=ODDS[j]
        a,b,c,d=1+2*l,1+2*u,1+2*L,1+2*U
        x=m*a/c if total else m
        y=m*R**8*(b/d if total else 1)
        high=(1+x)/(a+c*x)
        low=(1+y)/(b+d*y)
        assert high-low>F(508,1000)
        assert (high<SWITCH)==total
        print("full" if total else "vacant",float(high),float(low),float(high-low))


def verify():
    seven()
    assert R**8*F(SCALE+16,SCALE-16)**2<K
    assert WIDTH/2+F(2,1<<24)<F(24991,100000)
    for name,rows,l,h in (("vacant",vacant(),WIDTH,SWITCH),("full",full(8),SWITCH,F(1))):
        n,m,margin=compare(rows,l,h)
        print(name,n,m,float(margin))
        assert (n,m)==((8,12) if name=="vacant" else (42,365))
    single_failures()


if __name__=="__main__":
    verify()
