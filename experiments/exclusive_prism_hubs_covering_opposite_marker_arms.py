"""Integer certificate for the two occupied sectors with a common normalization."""
from functools import lru_cache
from math import ceil,exp,log

from bounding_contacts_repeated_below_independent_prism_twins import (
    F,S,Q,END,UNIT,ONE,HALF,GRID,parent,group,mul,largest,
)

HEIGHT = 22
SLOPE = F(56,25)**2
PRICE = F(16,17)


def charged(x):
    """Common upper bound after allocating 3/50 of the shared constraint."""
    return max((3+53*x)/50,(3+91*x)/(50*(1+x)))


@lru_cache(None)
def power(k,d):
    """A unit at height d, retaining k slots after losing its parent."""
    if not d:
        return END
    return parent(mul(*([ordinary(d-1)]*k)))


@lru_cache(None)
def ordinary(d):
    return largest([HALF,power(5,d)]) if d else UNIT


@lru_cache(None)
def surviving(r,k,d):
    """Noncontact unit with k available slots and r reserved opposite contacts."""
    if not d:
        return END
    sub = largest([HALF,surviving(r,5,d-1)])
    choices = []
    for i in range(k+1):
        for j in range(min(r,k-i)+1):
            v = mul(*([power(4,d-1)]*i+[power(3,d-1)]*j))
            g = group(v,PRICE**(r-j)) if i+j else ONE
            choices.append(mul(g,*([sub]*(k-i-j))))
    return parent(largest(choices))


@lru_cache(None)
def arm(a,b,c,e):
    # a neighbors of x, b of y. c from x also see w. e shared by x,y.
    # Every contact of y and each of the c sees w after z is removed.
    direct = mul(*([power(3,HEIGHT)]*(c-e)+[power(2,HEIGHT)]*e))
    last = group(direct,PRICE**(b-e)) if c else ONE
    return mul(last,*([surviving(b+c-e,4,HEIGHT)]*(a-c)))


def line(cap,a,b):
    """An upper bound on a*U+b-SLOPE*L for U <= C_j L^(j/Q)."""
    ratio = a/SLOPE
    def y(j):
        t = j/Q
        return (log(cap[j-1]/S)+t*log(t*float(ratio)))/(1-t)
    j = min(range(1,Q),key=lambda i:y(i)+log(1-i/Q))
    v = ceil(S*exp(y(j)))+1
    assert v**(Q-j)*(Q*S*ratio.denominator)**j >= cap[j-1]**Q*(j*ratio.numerator)**j
    return a*F((Q-j)*v,Q*S)+b


@lru_cache(None)
def offset(cap,shared):
    if not shared:
        return line(group(cap,F(1)),F(1),F(0))

    def tangent(u):
        a = F(88,50)/(1+u)**2
        b = (3+91*u)/(50*(1+u))-a*u
        return line(cap,a,b)
    return max(line(cap,F(53,50),F(3,50)),min(tangent(F(i,20)) for i in range(21)))


def width(left,right):
    lower = SLOPE-1-left-right
    assert lower>0
    return F(31,25)**2/lower


def certificate():
    rows = {}
    for a in range(6):
        for b in range(1+a):
            for c in range(1+a):
                for d in range(1+b):
                    for e in range(1+min(c,d)):
                        x = arm(a,b,c,e)
                        y = arm(b,a,d,e)
                        rows[a,b,c,d,e] = width(offset(x,True),offset(y,True))
    top = max(rows,key=rows.get)
    worst = rows[top]
    print("cases,maximum,width",len(rows),top,worst,float(worst))
    # Four- and five-slot recursions never branch at the exceptional units.
    visits = 2*(5**(HEIGHT+2)-1)//4
    bound = worst+64*F(visits,GRID)
    print("outward bound",float(bound))
    assert bound < F(499,1000)
    assert bound/2+F(1,1<<23)<F(1,4)
    simple = arm(5,5,0,0)
    print("opposite full groups with shared and separate charges",
          float(rows[5,5,0,0,0]),float(width(*([offset(simple,False)]*2))))
    return rows


if __name__=="__main__":
    certificate()
