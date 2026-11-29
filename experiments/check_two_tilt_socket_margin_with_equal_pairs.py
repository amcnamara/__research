"""Independently enclose the signed-socket tilt by conditioning on equal literal pairs."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod

from check_lean_two_bank_native_margin import MASS,LARGE,SMALL,evaluate,plus,power,scale,times
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import COST_TILT as Z, COUNT_TILT as U

UNIT=1<<60
SLOPE=F(23234901,10**9)
FINAL_SLOPE=F(23235,10**6)


@cache
def price(k, count):
    return Z**k*U**(count-30)


@cache
def rounded(k, count):
    return int(UNIT*price(k,count))+1


@cache
def weight(m,n):
    # The other 30-m-n pairs are mixed and contribute exactly one false bit.
    return 2**(30-m-n)*sum(comb(m,i)*comb(n,j)*rounded(min(i,j),30-m-n+2*(i+j))
                            for i in range(m+1) for j in range(n+1))


def conditional_table(upper):
    values=[]
    for m in range(16):
        row=[]
        for n in range(16):
            if upper:
                value=F(weight(m,n),UNIT*2**30)
            else:
                value=sum(comb(m,i)*comb(n,j)*price(min(i,j),30-m-n+2*(i+j))
                          for i in range(m+1) for j in range(n+1))/2**(m+n)
            row.append(value)
        values.append(row)
    return values


def score(table,x,y):
    def pmf(a):
        return [comb(15,i)*(1+a)**i*(1-a)**(15-i)/2**15 for i in range(16)]
    w,v=pmf(F(x)),pmf(F(y))
    return sum(w[i]*v[j]*table[i][j] for i,j in product(range(16),repeat=2))


def surface(sign, orientation):
    def weights(direction,s):
        a,b=plus(MASS,scale(direction,s)),plus(MASS,scale(direction,-s))
        return [scale(times(power(a,i),power(b,15-i)),comb(15,i)) for i in range(16)]
    left,right=weights(LARGE,orientation),weights(SMALL,sign*orientation)
    result={}
    for i,j in product(range(16),repeat=2):
        result=plus(result,scale(times(left[i],right[j]),weight(i,j)))
    return result


def triangle_checks(upper):
    den=UNIT*2**60
    origin=sum(comb(15,i)*comb(15,j)*weight(i,j) for i,j in product(range(16),repeat=2))
    assert F(origin,den)==score(upper,0,0)
    center=scale(power(MASS,30),2*origin*SLOPE.denominator)
    square=times(plus(power(LARGE,2),power(SMALL,2)),power(MASS,28))
    high=plus(center,scale(square,den*SLOPE.numerator))
    sizes=[]
    for sign in (1,-1):
        low=scale(plus(surface(sign,1),surface(sign,-1)),SLOPE.denominator)
        keys=[(i,j) for i in range(31) for j in range(31-i)]
        differences=[high[k]-low.get(k,0) for k in keys]
        assert min(differences)==0
        assert max(sum(low.values()),sum(high.values()))<2**256
        for r,s,w in product(range(3),repeat=3):
            mass=r+s+w
            if not mass:
                continue
            x,y=F(r+s,mass),F(sign*r,mass)
            predicted=(score(upper,x,y)+score(upper,-x,-y))/2
            assert F(evaluate(low,r,s,w),2*den*mass**30*SLOPE.denominator)==predicted
        sizes.append((sign,differences.count(0),evaluate(low,2**(31*256),2**256,1).bit_length()))
    return origin,den,sizes


def log_bounds(x,n):
    x=F(x)
    term=(x-1)/(x+1)
    value=2*sum(term**(2*i+1)/(2*i+1) for i in range(n))
    tail=2*abs(term)**(2*n+1)/((2*n+1)*(1-term**2))
    return value-tail,value+tail


def rates(center):
    b=F(3,32)+F(1,10**12)
    results=[]
    for spend in (53,45,44,43,38):
        upper=center+4*FINAL_SLOPE/(2**35)+U**30/2**spend
        lo,hi=log_bounds(upper,8)
        lz,uz=log_bounds(Z,8)
        l2,u2=log_bounds(2,18)
        bounds=(30*b*lz-hi-F(60,3571320)*u2,30*b*uz-lo-F(60,3571320)*l2)
        results.append((spend,*(float(x) for x in bounds)))
        if spend==53:
            assert bounds[0]>F(22,10**13)
        if spend==43:
            assert bounds[1]<F(22,10**13)
        if spend==38:
            assert bounds[1]<0
    return results


def short_literal_records():
    """Compare grouping by equal pairs against every literal word on two slots per bank."""
    rows = tuple(product((0, 1), repeat=2))
    checks = 0
    for x, y in ((F(1, 3), F(-2, 5)), (F(1), F(-1)), (F(0), F(1, 2))):
        for sign in (1, -1):
            biases = [sign*x, sign*y]
            direct = grouped = F(0)
            for word in product(rows, repeat=4):
                hits = [word[:2].count((0, 0)), word[2:].count((0, 0))]
                count = sum(2-left-right for left, right in word)
                probability = prod((1 + (1 if a == b else -1)*biases[i//2])/4
                                   for i, (a, b) in enumerate(word))
                direct += probability * Z**min(hits) * U**(count-4)
                checks += 1
            for m, n in product(range(3), repeat=2):
                pm, pn = [(1+bias)/2 for bias in biases]
                outer = comb(2,m)*pm**m*(1-pm)**(2-m)*comb(2,n)*pn**n*(1-pn)**(2-n)
                for i,j in product(range(m+1), range(n+1)):
                    grouped += (outer * comb(m,i)*comb(n,j)/2**(m+n)
                                * Z**min(i,j)*U**(2*(i+j)-m-n))
            assert direct == grouped
    return checks


def signed_group_modes():
    checks = 0
    for n in range(1, 50):
        for k in range(n+1):
            masses = [comb(n,j)*k**j*(n-k)**(n-j) for j in range(n+1)]
            assert sum(masses) == n**n and masses[k] == max(masses)
            assert (1+n)*masses[k] >= n**n
            checks += 1
    return checks

if __name__=="__main__":
    print("Concrete two-slot literal words and signed-group modes", short_literal_records(), signed_group_modes())
    actual=conditional_table(False)
    upper=conditional_table(True)
    assert all(0 <= upper[i][j]-actual[i][j] <= F(1,UNIT)
               for i,j in product(range(16),repeat=2))
    assert SLOPE+F(30,UNIT)<FINAL_SLOPE
    origin,den,checks=triangle_checks(upper)
    assert score(actual,1,-1)==((U+1/U)/2)**15
    unequal=(score(actual,F(1,3),F(-2,5))+score(actual,F(-1,3),F(2,5)))/2
    print("Dyadic conditional cell units, origin numerator, denominator, triangle zeros and packed size",
          UNIT,origin,den,checks)
    print("Common sign at (1/3,-2/5), actual center, centered upper and q=35 rates",
          float(unequal),float(score(actual,0,0)),float(F(origin,den)),rates(F(origin,den)))
