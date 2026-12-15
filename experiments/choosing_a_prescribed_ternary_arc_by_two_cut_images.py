"""A ternary sum table on row pairs. The extra trit records one prescribed arc."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from looking_for_a_visible_kernel_in_one_ternary_basis import (
    f, bits, drop, response, partitions, frames)

def reduced(B,r):
    a,b=r
    # Canonical remainder, unlike a stop at the first uncovered pivot.
    for j,(x,y) in B.items():
        if (a>>j)&1:
            a,b=f.plus((a,b),(y,x))
        elif (b>>j)&1:
            a,b=f.plus((a,b),(x,y))
    return a,b


class Chart:
    def __init__(self,E,data,request):
        n=self.n=len(data)
        self.full=(1<<n)-1
        self.E,self.data,self.request=E,data,request
        self.rows=list(f.port_rows(E,data))
        C,L=f.equations(self.rows)
        self.C,self.L=C,L
        B={}
        for row in C:
            f.add(B,drop(row))
        if len(B)!=n:
            raise ValueError("need an unbalanced chart")
        I,_=f.choose(C,L)
        if len(I)!=n:
            raise ValueError("no basis found")
        self.I=I
        ends=defaultdict(list)
        for v,(_,P,_) in enumerate(data):
            for e in P:
                ends[e].append(v)
        if len(ends)!=2*n or any(len(p)!=2 for p in ends.values()):
            raise ValueError("incomplete boundary ports")
        self.arcs=list(ends.values())
        site=next(((u,x) for u in ends for (x,y),i in E[u][2].items() if i==request),None)
        if site is None:
            raise ValueError("only exterior requests")
        e,x=site
        self.pin=f.plus(f.L(e+1),f.L(0,-x))
        self.A,self.p,b,self.d=response(C,L,I,self.pin)
        self.b=f.total(*(f.L(i,v) for i,v in enumerate(b)))
        self.planes=[(f.L(i),f.total(*(f.L(j,f.value(a,f.L(i)))
                                    for j,a in enumerate(self.A)))) for i in range(n)]
        self.width=lru_cache(maxsize=65536)(self.width)

    def space(self,S):
        B={}
        for i in bits(S):
            for r in self.planes[i]:
                f.add(B,r)
        return B

    def links(self):
        loc=[{},{}]
        for i,((_,ports,_),terms) in enumerate(zip(self.data,self.rows)):
            for j,(e,r) in enumerate(zip(ports,terms)):
                loc[j<2][e]=(i,f.value(r,f.L(e+1)))
        assert loc[0].keys()==loc[1].keys()
        return [(i,loc[1][e][0],a*loc[1][e][1]%3) for e,(i,a) in loc[0].items()]

    def width(self,S):
        # The opposite block has equal rank by signed orthogonality.
        if 2*S.bit_count()>self.n:
            S^=self.full
        B={}
        for i in bits(S):
            a,b=self.A[i]
            f.add(B,(a&~S,b&~S))
        return 2*len(B)

    def physical(self,S):
        return sum(((S>>i)^(S>>j))&1 for i,j in self.arcs)

    def greedy(self,prefer=0):
        # Laminar clustering. The approximation for guaranteed acquisition is
        # independent of these quick trials.
        H={1<<i:i for i in range(self.n)}
        while len(H)>1:
            def cost(uv):
                a,b=uv
                S=a|b
                return (self.width(S),self.physical(S),abs(a.bit_count()-b.bit_count()),
                        ((S<<prefer)|(S>>(self.n-prefer)))&self.full)
            a,b=min(combinations(H,2),key=cost)
            H[a|b]=(H.pop(a),H.pop(b))
        return H[self.full]

    def solve(self,T,cap=6,log=None):
        layout=[]
        def order(t):
            if type(t)==int:
                S=1<<t
                layout.append((S,None))
            else:
                a,b=map(order,t)
                assert not a&b
                S=a|b
                layout.append((S,(a,b)))
            return S
        assert order(T)==self.full
        w=max(self.width(S) for S,_ in layout)
        if cap is not None and w>cap:
            return None
        g=max(self.physical(S) for S,_ in layout)
        pool={}
        peak=lost=0
        for S,children in layout:
            B=dict(sorted(self.space(self.full^S).items(),reverse=True))
            R={}
            def insert(u,z,a,n):
                # z is the assignment of original basis residuals in S.
                if (u,a) in R:
                    t,m=R[u,a]
                    R[u,a]=(t,m+n)
                else:
                    R[u,a]=(z,n)
            if children is None:
                i=S.bit_length()-1
                _,A=self.planes[i]
                for x,y in ((0,0),(0,1),(0,2),(1,0),(2,0)):
                    z=f.L(i,x)
                    u=f.plus(f.total(*([A]*x)),f.L(i,-y))
                    if not any(reduced(B,f.plus(u,self.b))):
                        insert(u,z,f.value(self.p,z),1)
            else:
                X,Y=map(pool.pop,children)
                classes=defaultdict(list)
                for (u,a),(z,n) in X.items():
                    classes[reduced(B,u)].append((u,a,z,n))
                for (v,c),(t,m) in Y.items():
                    key=reduced(B,f.plus(v,self.b))[::-1]
                    for u,a,z,n in classes.get(key,()):
                        insert(f.plus(u,v),f.plus(z,t),(a+c)%3,n*m)
            assert len(R)<=3**(1+self.width(S))
            peak=max(peak,len(R))
            if S!=self.full and len(R)>len({u for u,a in R}):
                lost+=1
            pool[S]=R
        tally=tuple(R.get((self.b[::-1],i),(None,0))[1] for i in range(3))
        if log is not None:
            log.append((self.n,w,g,peak,lost,tally,self.d))
        obj=R.get((self.b[::-1],-self.d%3))
        if obj is None:
            return False
        z,_=obj
        sol=f.solution(self.C+[f.plus(self.L[j],f.L(0,-f.value(f.L(i),z)))
                               for i,j in enumerate(self.I)])
        J=f.lift(self.E,self.data,self.rows,sol)
        assert self.request in J
        return J


def read(C, literal, log=None, *, cap=6):
    try:
        M=f.RainbowSource(C)
    except ValueError:
        return None
    rare={s.sites[b.bit_length()-1]*(-1 if m&b else 1):i
          for i,(s,(b,m)) in enumerate(zip(M.source.cores,M.local))}
    if literal not in rare:
        return None
    R=f.identify(M.triples,parallel=True)
    if R is None:
        return None
    sides,E=R
    for P in partitions(sides,E):
        count,D=frames(E,P)
        if not count:
            continue
        try:
            H=Chart(E,D,rare[literal])
        except ValueError:
            continue
        T=H.greedy()
        J=H.solve(T,cap,log)
        if J is False:
            return False
        if J:
            W=M.old_word(J,pay=False)
            assert W[abs(literal)]==int(literal>0)
            assert all(any(W[abs(x)]==int(x>0) for x in r) for r in C)
            return W
    return None
