"""Construct short layered gluing matrices with a controlled 7-adic winding."""
from collections import deque
from itertools import product
from math import gcd, lcm


I = (1,0,0,1)
S = (0,-1,1,0)
T = (1,1,0,1)


def mul(x,y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def inv(x):
    a,b,c,d = x
    return (d,-b,-c,a)


def proj(x):
    v = tuple(a%7 for a in x)
    return min(v,tuple(-a%7 for a in x))


def comm(x,y):
    return mul(mul(x,y),mul(inv(x),inv(y)))


def bounded_group_chart():
    paths = {proj(I):(I,0)}
    todo = deque([proj(I)])
    while todo:
        x = todo.popleft()
        a,n = paths[x]
        for g in (S,T,inv(T)):
            b = mul(a,g)
            key = proj(b)
            if key not in paths:
                paths[key] = b,n+1
                todo.append(key)
    assert len(paths) == 168
    return paths


def normal_chart(q,chart):
    leaf = (1,q,0,1)
    moves = {}
    for u,length in chart.values():
        g = mul(mul(u,leaf),inv(u))
        moves[proj(g)] = g,2*length+q
    paths = {proj(I):(I,0)}
    todo = deque([proj(I)])
    while todo:
        a,n = paths[todo.popleft()]
        for g,k in moves.values():
            x = mul(a,g)
            key = proj(x)
            if key not in paths:
                paths[key] = x,n+k
                todo.append(key)
    assert len(paths) == 168
    return paths


def build(B):
    L = lcm(*range(1,B+1))
    qs = []
    tmp = L
    for p in range(2,B+1):
        q = 1
        while tmp % p == 0:
            q *= p
            tmp //= p
        if q > 1:
            qs.append(q)
    d = next(q for q in qs if q%7 == 0)
    chart = bounded_group_chart()
    # For this fixed perfect group every element happens to be a single
    # commutator. The proof only needs bounded products of commutators.
    pairs = {}
    for a,b in product(chart,repeat=2):
        pairs.setdefault(proj(comm(a,b)),(a,b))
        if len(pairs) == 168:
            break
    assert set(pairs) == set(chart)
    layers = [normal_chart(q,chart) for q in qs if q != d]
    while len(layers)>1:
        new = []
        for i in range(0,len(layers)-1,2):
            lhs,rhs = layers[i:i+2]
            next_chart = {}
            for k,(a,b) in pairs.items():
                x,s = lhs[a]
                y,t = rhs[b]
                next_chart[k] = comm(x,y),2*(s+t)
            new.append(next_chart)
        if len(layers)%2:
            new.append(layers[-1])
        layers = new
    w,k = layers[0][proj(S)]
    u = comm((1,d,0,1),w)
    P = abs(u[2])
    assert abs(u[0]*u[3]-u[1]*u[2]) == 1
    assert all((a-b)%L == 0 for a,b in zip(u,I))
    assert P%L==0 and P//d%7 in (1,6) and gcd(P,u[0])==1
    return P,2*(k+d)


def parts(n,m=None):
    if not n:
        yield ()
    else:
        for i in range(1,min(n,m or n)+1):
            for tail in parts(n-i,i):
                yield (i,)+tail


def main():
    lengths = []
    for B in (9,12,16,23,32,49):
        P,size = build(B)
        lengths.append((B,P.bit_length(),size))
    cases = 0
    for p,a in ((2,3),(3,2),(5,1),(7,1),(11,1),(2,4),(5,2)):
        m = p**a
        L = lcm(*range(1,m))
        for part in parts(m):
            order = lcm(*part)
            remaining = order//gcd(order,L)
            assert remaining == (p if part==(m,) else 1)
            cases += 1
    print(f"{cases} symmetric cycle types at seven prime-power thresholds, "
          f"six controlled triangulation slopes (B, winding bits, layered word length) {lengths}")


if __name__ == "__main__":
    main()
