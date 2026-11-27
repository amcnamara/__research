"""Parity-code decoding and triangle-word checks on full Latin tables."""
from functools import lru_cache
from itertools import product
from random import Random


def table(a,b,c):
    k = len(a)
    return tuple(a[u] ^ b[v] ^ c[(u+v)%k] for u,v in product(range(k),repeat=2))


@lru_cache(None)
def square(k, part, target, anchor, base):
    delta = ((anchor-target)*pow(2,-1,k))%k
    positions = []
    for x,y in product((0,delta), repeat=2):
        r, s = (base+x)%k, (target-base+y)%k
        if part==0:
            u,v = (r+s)%k, -s%k
        elif part==1:
            u,v = -s%k, (r+s)%k
        else:
            u,v = r,s
        positions.append(k*u+v)
    return tuple(positions)


def spin_read(S, positions):
    return sum(S[p] for p in positions)%2


def decode(S, i,j, majority=False):
    k = int(len(S)**0.5)
    factors = []
    for part,(anchor,base) in enumerate(((i,j),(j,i),((i+j)%k,i))):
        factor = []
        for t in range(k):
            if majority:
                votes = sum(spin_read(S,square(k,part,t,anchor,z)) for z in range(k))
                bit = int(2*votes > k)
            else:
                bit = spin_read(S,square(k,part,t,anchor,base))
            factor.append(bit)
        factors.append(factor)
    return table(*factors)


def distance(x,y):
    return sum(a!=b for a,b in zip(x,y))


def all_small_tables():
    k = 3
    code = {table(w[:k],w[k:2*k],w[2*k:]) for w in product(range(2), repeat=3*k)}
    assert len(code)==128
    reject_bounds = 0
    for S in product(range(2),repeat=k*k):
        optimum = min(distance(S,T) for T in code)
        bad_test = 0
        nearest = k*k
        for i,j in product(range(k),repeat=2):
            relative = decode(S,i,j)
            # Add the single queried anchor to the three four-probe responses.
            phase = S[k*i+j]
            d = distance(S,tuple(v^phase for v in relative))
            nearest = min(nearest,d,k*k-d)
            bad_test += d
        assert optimum <= nearest <= 13*optimum
        assert k*k*optimum <= bad_test <= 14*k*k*optimum
        reject_bounds += k**4
    return len(code), reject_bounds


def distributed_corruption():
    k = 11
    rng = Random(991)
    count = 0
    for _ in range(15):
        a,b,c = ([rng.randrange(2) for _ in range(k)] for _ in range(3))
        T = table(a,b,c)
        offset = rng.randrange(k)
        S = tuple(t^int(v==(u+offset)%k) for t,(u,v) in zip(T,product(range(k),repeat=2)))
        for i,j in ((0,0),(0,3),(9,2),(7,10)):
            out = decode(S,i,j,majority=True)
            assert distance(T,out) in (0,k*k)
            count += 1
    return count


def discrepancy_control():
    neg = 0
    for h,s,t in product(range(3), repeat=3):
        flips = 0
        for u,v in product(range(3),repeat=2):
            count = sum((u+b*s+c*t)%3==0 and (v+a*h-c*t)%3==0
                        for a,b,c in product(range(2),repeat=3))
            flips += count%2
        assert flips==(6 if h*s*t else 0)
        neg += flips
    assert neg==48
    S = tuple(int(u==0 and v==0) for u,v in product(range(3),repeat=2))
    traps = [next(z for z in product(range(2),repeat=3) if sum(z)%2 != sign
                  and any(z)) for sign in S]
    switches = [(0,0,0),(1,1,0),(1,0,1),(0,1,1)]
    tests = 0
    for w in product(range(2), repeat=9):
        T = table(w[:3],w[3:6],w[6:])
        fail = 0
        for a,b,c in switches:
            for f,(u,v) in zip(traps,product(range(3),repeat=2)):
                fail += (w[u]^a,w[3+v]^b,w[6+(u+v)%3]^c)==f
        assert distance(S,T)==fail
        tests += 1
    return neg, tests


if __name__=="__main__":
    print("True codewords and tested local tuples:", all_small_tables())
    print("Line-wise exact reconstructions with adversarial transversal errors:",
          distributed_corruption())
    print("Base multiplicative-derivative negatives and local switch laws:",
          discrepancy_control())
