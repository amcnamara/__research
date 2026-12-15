"""Integer certificates in Z[sqrt(3)] for a joint-index assignment upper."""
from itertools import combinations_with_replacement
from math import sqrt

Z = (0,0)
b = sqrt(3)/2


def less(x,y):
    a,d = x[0]-y[0],x[1]-y[1]
    if not d:
        return a<0
    if d>0:
        return a<0 and a*a>3*d*d
    return a<=0 or a*a<3*d*d


def add(x,y):
    return (x[0]+y[0], x[1]+y[1])


def sub(x,y):
    return (x[0]-y[0], x[1]-y[1])


def value(x):
    return x[0]+sqrt(3)*x[1]


def solve(C):
    # Minimize negatives. One matched alternating tree per insertion.
    n = len(C)
    L,R = [Z]*(n+1),[Z]*(n+1)
    owner = [0]*(n+1)
    prev = [0]*(n+1)
    for i in range(1,n+1):
        owner[0] = i
        seen = set()
        slack = [None]*(n+1)
        at = 0
        while owner[at]:
            seen.add(at)
            row = owner[at]
            shift = None
            for j in range(1,n+1):
                if j in seen:
                    continue
                gap = sub(sub(C[row-1][j-1],L[row]),R[j])
                if slack[j] is None or less(gap,slack[j]):
                    slack[j],prev[j] = gap,at
                if shift is None or less(slack[j], shift):
                    shift,nxt = slack[j],j
            for j in range(n+1):
                if j in seen:
                    L[owner[j]] = add(L[owner[j]],shift)
                    R[j] = sub(R[j],shift)
                else:
                    slack[j] = sub(slack[j],shift)
            at = nxt
        while at:
            owner[at] = owner[prev[at]]
            at = prev[at]
    # The following independent checks suffice even without trusting the search.
    assert sorted(owner[1:])==list(range(1,n+1))
    obj = Z
    for i in range(n):
        for j in range(n):
            dual = add(L[i+1],R[j+1])
            assert not less(C[i][j],dual)
            if owner[j+1]==i+1:
                assert C[i][j]==dual
                obj = sub(obj,dual)
    return obj


def check(u):
    # Three +1, two of each primitive cube root, one -1 per amplitude.
    assert list(u)==sorted(u,reverse=True) and u[-1]>=0 and u[0]
    labels = [(a,x) for x in u for a in "pppzzwwm"]
    def c(a,x,d,y):
        if a==d:
            return Z
        if "m" in (a,d):
            return (-x*y*(2 if "p" in (a,d) else 1),0)
        return (0,-x*y)
    obj = solve([[c(a,x,d,y) for d,y in labels] for a,x in labels])
    norm = sum(x*x for x in u)
    residual = sub((25*norm,0),(3*obj[1],obj[0]))
    for k,x in enumerate(u):
        y = u[k//3]
        if less((0,y),(2*x,0)):
            residual = sub(residual,(4*x*x+3*y*y,-4*x*y))
    assert not less(residual,Z)
    return obj,residual,value(obj)/(16*norm)



def cases():
    n = 0
    for d in range(1,7):
        for t in combinations_with_replacement(range(4),d):
            if t[-1]:
                obj,residual,upper = check(t[::-1])
                if len(set(t)-{0})==1:
                    assert abs(upper-(1+3*b)/4)<2.e-15
                n += 1
    print("exact grid",n)


if __name__=="__main__":
    cases()
    for u in ((2,1),(2,2,1),(5,5,4,2),(7,6,6,5,0),(5,4,3,2,1),(8,7,7,7,6,6,6)):
        print(u,check(u))
