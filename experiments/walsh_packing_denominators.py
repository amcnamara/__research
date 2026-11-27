"""Exact ternary-clock law, shared Walsh membership circuit, and girth/nullity bounds."""

from collections import deque
from fractions import Fraction
from itertools import product
from math import lcm


def states(m):
    return [(kind,sign,i) for kind,sign,i in product(range(2),range(2),range(m))
            if (kind,sign,i)!=(0,1,0)]


def sign(i,j):
    return 1 if (i&j).bit_count()%2==0 else -1


def walsh_law(m):
    t=Fraction(1,3*m)
    x=[t/m**i for i in range(m)]
    y=[sum(sign(i,j)*v for j,v in enumerate(x)) for i in range(m)]
    return [(t if (kind,i)==(0,0) else ((1+kind)*t + (1-2*s)*(x if kind==0 else y)[i])/2)
            for kind,s,i in states(m)]


class Circuit:
    def __init__(self, bits):
        self.bits=bits
        self.gates=[]

    def gate(self,op,*args):
        self.gates.append((op,args))
        return self.bits+len(self.gates)-1

    def run(self,word):
        values=list(word)
        for op,args in self.gates:
            a=values[args[0]]
            if op=='not':
                result=not a
            else:
                b=values[args[1]]
                result={'and':a&b,'or':a|b,'xor':a^b}[op]
            values.append(int(result))
        return values


def membership(m):
    d=m.bit_length()-1
    c=Circuit(d+2)
    kind,s=d,d+1
    x=c.gate('not',kind)
    pos=c.gate('not',s)
    zero=c.gate('xor',s,s)
    one=c.gate('not',zero)
    decode=[one]
    for b in range(d):
        nbit=c.gate('not',b)
        decode=[c.gate('and',j,nbit) for j in decode]+[c.gate('and',j,b) for j in decode]
    chi=[zero]
    for i in range(1,m):
        b=(i&-i).bit_length()-1
        chi.append(c.gate('xor',chi[i^(1<<b)],b))
    xt=[c.gate('and',x,p) for p in decode]
    yt=[c.gate('and',kind,p) for p in decode]
    dplus=[[c.gate('and',p,pos) for p in kind_rows] for kind_rows in (xt,yt)]
    dminus=[[c.gate('and',p,s) for p in kind_rows] for kind_rows in (xt,yt)]
    both=c.gate('or',xt[0],xt[1])
    pairs=[(xt[i],xt[0]) for i in range(1,m)]+[(p,both) for p in yt]
    for i in range(m):
        mismatch=c.gate('xor',s,chi[i])
        agree=c.gate('not',mismatch)
        for tag,j,other in ((x,i,1),(kind,i-1,0)):
            if j<0:
                continue
            left=c.gate('or',c.gate('and',tag,agree),dminus[other][j])
            right=c.gate('or',c.gate('and',tag,mismatch),dplus[other][j])
            pairs.append((left,right))
    return c,pairs


def exact_solve(matrix,prime=None):
    """One homogeneous/augmented row elimination, returning pivots and echelon rows."""
    if prime:
        a=[list(row) for row in matrix]
    else:
        a=[list(map(Fraction,row)) for row in matrix]
    piv=[]
    top=0
    if not a:
        return piv,a
    for j in range(len(a[0])):
        p=next((i for i in range(top,len(a)) if a[i][j]),None)
        if p is None:
            continue
        a[top],a[p]=a[p],a[top]
        inv=pow(a[top][j],-1,prime) if prime else 1/a[top][j]
        a[top]=[(v*inv)%prime if prime else v*inv for v in a[top]]
        for i,row in enumerate(a):
            if i==top or not row[j]:
                continue
            scale=row[j]
            if prime:
                a[i]=[(v-scale*w)%prime for v,w in zip(row,a[top])]
            else:
                a[i]=[v-scale*w for v,w in zip(row,a[top])]
        top+=1
        piv.append(j)
        if top==len(a):
            break
    return piv,a


def laws():
    results=[]
    for m in (2,4,8,16,32):
        full=states(m)
        c,pairs=membership(m)
        d=m.bit_length()-1
        columns=[]
        for kind,s,j in full:
            bits=[(j>>b)&1 for b in range(d)]+[kind,s]
            values=c.run(bits)
            columns.append([values[u]-values[v] for u,v in pairs])
        rows=[list(row) for row in zip(*columns)]
        pp=walsh_law(m)
        assert len(c.gates)<=26*m+5 and len(full)==4*m-1
        assert all(sum(a*x for a,x in zip(r,pp))==0 for r in rows)
        assert sum(pp)==1 and min(pp)>=Fraction(1,12*m) and max(pp)<=Fraction(7,12*m)
        assert lcm(*(p.denominator for p in pp))==6*m**m
        matrix=[[1]*len(full)]+rows
        if m<=8:
            piv,solution=exact_solve([r+[int(i==0)] for i,r in enumerate(matrix)])
            assert piv==list(range(len(full))) and [r[-1] for r in solution]==pp
        # Full modular rank witnesses full real rank cheaply on the larger examples.
        assert len(exact_solve(matrix,101)[0])==len(full)
        results.append((m,len(c.gates),len(rows),len(str(6*m**m))))
    return results


def girth(adj):
    best=len(adj)+1
    for root in range(len(adj)):
        level=[-1]*len(adj)
        parent=[-1]*len(adj)
        level[root]=0
        queue=deque([root])
        while queue:
            x=queue.popleft()
            for y in adj[x]:
                if level[y]<0:
                    level[y]=level[x]+1
                    parent[y]=x
                    queue.append(y)
                elif parent[x]!=y and parent[y]!=x:
                    best=min(best,level[y]+level[x]+1)
    return best


def cubic_cayley():
    # Two displayed permutations generate the finite group; edges go to its
    # right translates by identity and the two generators on the opposite shore.
    identity=tuple(range(5))
    gen=(identity,(1,2,3,4,0),(2,0,4,1,3))
    def times(a,b):
        return tuple(a[j] for j in b)
    group={identity}
    queue=deque([identity])
    while queue:
        x=queue.popleft()
        for h in gen:
            y=times(x,h)
            if y not in group:
                group.add(y)
                queue.append(y)
    words=sorted(group)
    return [[int(y in {times(x,h) for h in gen}) for y in words] for x in words]


def spectral():
    cases=[]
    for n,offsets in [(4,[0,1]),(10,[0,1]),(15,[0,1]),(7,[0,1,3]),(8,[0,1,3])]:
        cases.append([[int((j-i)%n in offsets) for j in range(n)] for i in range(n)])
    # Transversals of the 3-by-3 Latin square supply genuine cubic perfect packings.
    cases.append([[int(v in (r,3+c,6+(r+c)%3)) for r,c in product(range(3),repeat=2)]
                  for v in range(9)])
    cases.append(cubic_cayley())
    details=[]
    perfect_counts=[]
    for matrix in cases:
        n=len(matrix)
        degree=sum(matrix[0])
        adj=[[] for _ in range(2*n)]
        for i,row in enumerate(matrix):
            for j,b in enumerate(row):
                if b:
                    adj[i].append(n+j)
                    adj[n+j].append(i)
        g=girth(adj)
        t=(g-1)//4
        piv,_=exact_solve(matrix)
        delta=n-len(piv)
        assert delta*(degree-1+t*degree)<=n*(degree-1)
        root=0
        active={root:1}
        previous={}
        for j in range(1,2*t+1):
            nxt={v:sum(active.get(u,0) for u in adj[v])-
                 (degree if j==2 else degree-1)*previous.get(v,0) for v in range(2*n)}
            nxt={v:w for v,w in nxt.items() if w}
            assert set(nxt.values())=={1} and len(nxt)==degree*(degree-1)**(j-1)
            previous,active=active,nxt
        details.append((degree,n,g,delta))
        if delta<=12:
            piv,aug=exact_solve([row+[1] for row in matrix])
            assert n not in piv
            free=sorted(set(range(n))-set(piv))
            found=set()
            for bits in product(range(2),repeat=len(free)):
                word=[None]*n
                for col,b in zip(free,bits):
                    word[col]=b
                for col,row in zip(piv,aug):
                    word[col]=row[-1]-sum(row[j]*word[j] for j in free)
                if all(v in (0,1) for v in word):
                    found.add(tuple(map(int,word)))
            if n<=10:
                brute={word for word in product(range(2),repeat=n) if
                       all(sum(v*b for v,b in zip(row,word))==1 for row in matrix)}
                assert found==brute
            perfect_counts.append((n,len(found)))
    return details,perfect_counts


if __name__=='__main__':
    print('states m, membership gates, equalities, exact denominator decimal digits',laws())
    print('degree, shore size, girth, rational nullity; packing counts',spectral())
