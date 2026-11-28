"""Check the multirow response transform and minimal masks hiding a false word."""
from itertools import combinations, product


def parity(h,w):
    return (h&w).bit_count()&1


def block(R,w):
    return sum(parity(h,w)<<j for j,h in enumerate(R))


def response_control(n,k,W,corrupt):
    N=1<<n
    q=1<<k
    hits=[0]*N
    signed=[0]*N
    legal=0
    total=0
    for i,R in enumerate(product(range(N),repeat=k)):
        possible=sorted({block(R,w) for w in W})
        z=possible[(i//3)%len(possible)]
        if corrupt and i%5==1:
            z^=1
        legal+=z in possible
        total+=1
        for w in range(N):
            hits[w]+=z==block(R,w)
        for u in range(1,q):
            h=0
            for j,row in enumerate(R):
                if u&(1<<j):
                    h^=row
            signed[h]+=(-1)**parity(u,z)
    for w in range(N):
        assert sum(v*(-1)**parity(h,w) for h,v in enumerate(signed))==q*hits[w]-total
    assert q*sum(hits[w] for w in W)-len(W)*total>=q*legal-len(W)*total
    if q*legal>len(W)*total:
        assert max(q*hits[w]-total for w in W)>0


def minimal(n,k):
    N=1<<n
    kernels={tuple(w for w in range(1,N) if block(R,w)==0)
             for R in product(range(N),repeat=k)}
    constraints=[sum(1<<v for v in ker) for ker in kernels]
    for sizes in range(1,N):
        for W in combinations(range(1,N),sizes):
            bits=sum(1<<w for w in W)
            if all(bits&c for c in constraints):
                return sizes


if __name__=='__main__':
    for W in ((1,), (1,3), (1,2,3), (1,4,7), (0,2,4,6)):
        for k in (1,2,3):
            for corrupt in (False,True):
                response_control(3,k,W,corrupt)
    for n,k in ((2,1),(3,1),(3,2),(4,1),(4,2),(4,3)):
        assert minimal(n,k)==(1<<(k+1))-1
    print('30 arbitrary-witness response rules and six sharp minimum blocking sizes passed.')
