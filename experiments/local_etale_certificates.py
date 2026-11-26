"""Check the flagged quadratic local charts, their precision lifts and configuration valuations."""
from itertools import combinations, product
from math import comb, prod


class Quadratic:
    def __init__(self, M, k):
        self.M=M
        self.k=k
        self.mod=1<<k

    def value(self,a,b=0):return a%self.mod,b%self.mod

    def add(self,x,y):return self.value(x[0]+y[0],x[1]+y[1])

    def sub(self,x,y):return self.value(x[0]-y[0],x[1]-y[1])

    def mul(self,x,y):
        a,b=x
        c,d=y
        return self.value(a*c+b*d*self.M**2,a*d+b*c+b*d)

    def conjugate(self,x):return self.value(x[0]+x[1],-x[1])

    def power(self,x,e):
        v=self.value(1)
        while e:
            if e&1:v=self.mul(v,x)
            x=self.mul(x,x)
            e//=2
        return v

    def inverse(self,x):
        con=self.conjugate(x)
        norm=self.mul(x,con)
        assert norm[1]==0 and norm[0]%2
        return self.mul(con,self.value(pow(norm[0],-1,self.mod)))

    def polynomial(self,x,a):
        return self.add(self.sub(self.mul(x,x),x),self.value(a))

    def root(self,a):
        v=self.value(0,a%2)
        precision=1
        while precision<self.k:
            derivative=self.sub(self.add(v,v),self.value(1))
            v=self.sub(v,self.mul(self.polynomial(v,a),self.inverse(derivative)))
            precision*=2
        assert self.polynomial(v,a)==(0,0)
        assert (v[0]%2,v[1]%2)==(0,a%2)
        return v

    def chart(self,r,z):
        return self.add(r,self.mul(self.sub(self.value(1),self.add(r,r)),self.value(z)))

    def read(self,r,t):
        delta=self.sub(self.value(1),self.add(r,r))
        z=self.mul(self.sub(t,r),self.inverse(delta))
        assert z in ((0,0),(1,0))
        return z[0]


def chart_cases():
    q=(3,5,7,11,13,17)
    M=prod(q)
    signed=[p if p%4==1 else -p for p in q]
    query=[signed[0]*signed[3],signed[1]*signed[2]*signed[4]]
    a=[(1-v)//4 for v in signed+query]
    count=0
    for k in (1,2,3,4,7,17,32,63):
        R=Quadratic(M,k)
        roots=[R.root(v) for v in a]
        for word in product(range(2),repeat=3):
            act=[2*i+b for i,b in enumerate(word)]+[6,7]
            for extras in product(range(2),repeat=5):
                ts=[(0,0)]*8
                for i,z in zip(act,extras):
                    ts[i]=R.chart(roots[i],z)
                    assert R.polynomial(ts[i],a[i])==(0,0)
                    assert R.conjugate(ts[i])==(R.sub(R.value(1),ts[i]) if a[i]%2 else ts[i])
                assert [R.read(roots[i],ts[i]) for i in act]==list(extras)
                count+=1
        if k<=4:
            pts=list(product(range(1<<k),repeat=2))
            for j,r in enumerate(roots):
                assert {t for t in pts if R.polynomial(t,a[j])==(0,0)}=={r,R.sub((1,0),r)}
            exp=3*(1<<(k-1))
            for v in pts:
                test=R.power(v,exp)
                assert test==R.value(int(bool((v[0]%2) or (v[1]%2))))
    return count


def val2(k):
    assert k>0
    return (k&-k).bit_length()-1


def config_cases():
    count=0
    for t in range(1,7):
        n=1<<t
        for d in range(1,n+1):
            assert val2(comb(n,d))==t-val2(d)
            count+=1
    # Non-full parameterized supports: exact stabilizers of a chosen subset
    # of a two-orbit cover, not only the aggregate binomial calculation.
    orbits=0
    for t in (1,2):
        n=1<<t
        points=range(2*n)
        for d in range(1,2*n+1):
            pending={frozenset(S) for S in combinations(points,d)}
            while pending:
                S=next(iter(pending))
                orbit={frozenset(x^g for x in S) for g in range(n)}
                pending-=orbit
                assert val2(len(orbit))>=max(0,t-val2(d))
                orbits+=1
    return count,orbits


if __name__=='__main__':
    print('flagged Hensel charts and Frobenius at precisions through 63',chart_cases())
    print('sharp subset valuations, actual configuration orbits',config_cases())
