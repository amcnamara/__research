"""Positive two-word bond identities and rational first-entrance estimates at the printed rate."""

from fractions import Fraction as F
from itertools import product

from affine_heat_bath_on_received_signed_marks import PENALTY
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from first_polarized_fill_on_received_folded_socket_marks import first_entry, score_at_stop


def log_bounds(x, terms=20):
    """The atanh series with rational geometric remainder, for positive moderate ratios."""
    h = (x-1)/(x+1)
    bound = 2*abs(h)**(2*terms+1)/((2*terms+1)*(1-h*h))
    center = 2*sum(h**(2*j+1)/(2*j+1) for j in range(terms))
    return center-bound, center+bound


def constants():
    a = 1-PENALTY
    beta = -log_bounds(PENALTY)[0]
    d = F(DEGREE,60)
    start = F(8,10**7)
    s = F(1,2500)
    q = a/(2-a)
    upper = lambda x: log_bounds(x)[1]
    c0 = d*(beta*(F(1,2)+start)+upper(1-a/2))
    margin = s*(F(1,2)+F(1,48)-d*q*F(2,5))-c0
    assert margin > F(3,10**7)
    assert start**2/120 > F(53,10**16) > F(431,10**17)
    assert d*beta*F(1000001,1000000)/2**49 < F(431,10**17)
    assert d*(beta*(F(1,2)+start)+upper(1-a/2)+2*q/F(2**48))-s/2 < -F(18,10**5)
    t=F(978,1000)
    lower=sum(t**(k-2)/F(2*k*(2*k-1)) for k in range(1,25))
    slope=sum((k-2)*t**(k-3)/F(2*k*(2*k-1)) for k in range(1,25))
    assert min(lower-t*slope,lower+(1-t)*slope)>F(68,100)
    z=F(31,20)
    u=F(65,1000)
    factor=F(1000001,1000000)
    common=(1+factor*(s+u))/4
    out=upper(2/z)+d*(beta*(F(1,2)+start)+upper(1-a+z*a*common))-F(68,100)*u
    assert out < -F(38,100000)
    assert d*z*a*factor/(4*(1-a+z*a*common)) > F(68,100)
    return tuple(map(float,(margin,out,c0,start**2/120,d*beta/F(2**49))))


def joint_bonds(rows, names, a):
    words=range(1<<names)
    legal={word:tuple(((word&m).bit_count()&1)==rhs for m,rhs in rows) for word in words}
    left={(x,y):F(0) for x in words for y in words}
    right=left.copy()
    size=len(rows)
    for mask in range(1<<size):
        f=mask.bit_count()
        accepted=[w for w in words if all(ok or not(mask>>j&1) for j,ok in enumerate(legal[w]))]
        if not accepted:
            continue
        null=len(accepted)
        assert not null&(null-1)
        rank=names-(null.bit_length()-1)
        weight=a**f*(1-a)**(size-f)
        for x in accepted:
            passed=sum(legal[x])
            keep=a**f*(1-a)**(passed-f)
            for y in accepted:
                left[x,y]+=(1-a)**(size-passed)*keep/null
                right[x,y]+=weight*F(2**rank,2**names)
    checks=0
    for x,y in product(words,repeat=2):
        assert left[x,y]==right[x,y]==right[y,x]
        both=sum(a and b for a,b in zip(legal[x],legal[y]))
        for z in (F(1), F(31,20), F(2)):
            assert right[x,y] <= z**(-names) * (1-a)**(size-both)*(1-a+a*z)**both
            checks+=1
    return checks


def actual_stops():
    reporting=[]
    numbers={2620:1,2680:3,2685:13,2703:16,2705:3}
    for seed, end in numbers.items():
        lift,w,x,t,hit,(s,r),updates,seen=first_entry(seed,end)
        assert hit and t==end and s>F(1,2500) and 4*r>s
        scores,private=score_at_stop(lift,w,seen,19233+seed)
        passing=16*min(scores)<45*lift.pivots
        assert passing==(seed in (2620,2680))
        reporting.append((seed,t,s,r,updates[-1],scores,private))
    return reporting


if __name__=="__main__":
    print("signed margin, pair price, baseline, start-tail rate and honest no-open rate",
          constants(),flush=True)
    rows=[(15,0),(23,1),(27,1),(39,0),(51,1),(15,1)]
    print("two-word, sign and rank-interpolation checks",joint_bonds(rows,6,F(2,7)),flush=True)
    for receipt in actual_stops():
        print("first entrance on the fixed folded prototype",receipt,flush=True)
