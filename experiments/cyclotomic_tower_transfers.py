"""Radix-ordered products, small relative traces, norms and explicit ladder lifts."""
from itertools import permutations, product
from random import Random

from cyclic_euler_norms import bits, compile_cyclic, gcdbin


def binary_span(vectors):
    basis = {}
    for v in vectors:
        v=set(v)
        while v and max(v) in basis:
            v ^= basis[max(v)]
        if v:
            basis[max(v)]=v
    return list(basis.values())


def mul4(x,y):
    a,b=x,0
    while y:
        if y&1: b^=a
        y>>=1
        a<<=1
        if a&4: a^=7
    return b


def eta(n):
    return (1,2,3)[n%3]


def radix_zero(stages,w,h):
    if not h:
        row={0}
        for stage in stages:
            dest=set()
            for a,b,e in stage:
                if a in row: dest ^= {b}
            row=dest
        return w-1 not in row
    base=[{(0,0)}]
    for digit in range(h-1):
        stage=stages[digit] if digit<len(stages) else [(a,a,0) for a in range(w)]
        emitted=[]
        for v in base:
            dest=[set(),set(),set()]
            for carry,src in v:
                for a,b,e in stage:
                    if a==src:
                        c,r=divmod(carry+e,3)
                        dest[r]^={(c,b)}
            emitted.extend(dest)
        base=binary_span(emitted)
    terminal=[int(i==w-1) for i in range(w)]
    for i in range(len(stages)-1,h-2,-1):
        pr=[0]*w
        for a,b,e in stages[i]:
            pr[a] ^= mul4(terminal[b],eta(e) if i==h-1 else 1)
        terminal=pr
    for vec in base:
        coeff=0
        for c,a in vec:
            coeff ^= mul4(eta(c),terminal[a])
        if coeff: return False
    return True


def expanded(stages,w):
    row=[{0}]+[set() for _ in range(w-1)]
    for i,stage in enumerate(stages):
        nr=[set() for _ in range(w)]
        for a,b,e in stage:
            nr[b] ^= {x+3**i*e for x in row[a]}
        row=nr
    return row[-1]


def direct_zero(poly,h):
    L=3**h
    reduced=0
    for e in poly: reduced ^= 1<<(e%L)
    phi=((1<<(2*(L//3)))|(1<<(L//3))|1) if h else 3
    while reduced.bit_length()>=phi.bit_length():
        reduced ^= phi<<(reduced.bit_length()-phi.bit_length())
    return not reduced


def subset_instance(n,clauses):
    items=[]
    for i in range(n):
        for bit in (0,1):
            weight=10**i
            for j,c in enumerate(clauses):
                weight += 10**(n+j)*sum(abs(v)==i+1 and (v>0)==bool(bit) for v in c)
            items.append(weight)
    for j in range(len(clauses)):
        items.extend([10**(n+j),2*10**(n+j)])
    target=sum(10**i for i in range(n))+4*sum(10**(n+j) for j in range(len(clauses)))
    return items,target


def sums(weights):
    counts={0:1}
    for w in weights:
        old=counts.copy()
        for a,b in old.items(): counts[a+w]=counts.get(a+w,0)+b
    return counts


def test_trace(rng):
    for _ in range(24):
        weights=[rng.randrange(1,9) for _ in range(rng.randrange(2,7))]
        cs=sums(weights)
        t=rng.randrange(sum(weights)+1)
        u=1
        while u<=sum(weights)+t: u*=3
        cur={(e-t)%(3*u):v for e,v in cs.items()}
        step=1
        while step<u:
            nex=cur.copy()
            for a in (pow(4,step,3*u),pow(4,2*step,3*u)):
                for e,v in cur.items():
                    j=e*a%(3*u)
                    nex[j]=nex.get(j,0)+v
            cur=nex;step*=3
        # X^(2u)=-X^u-1 in characteristic zero.
        rem=[0]*(2*u)
        for e,v in cur.items():
            if e<2*u: rem[e]+=v
            else:
                rem[e-u]-=v
                rem[e-2*u]-=v
        assert rem==[u*cs.get(t,0)]+[0]*(2*u-1)
    for clauses in ([(1,2),(-1,2)], [(1,),(-1,)],[(1,1,2)],[],[()]):
        n=2
        weights,t=subset_instance(n,clauses)
        sat=sum(all(any(bool(x&(1<<(abs(a)-1)))==(a>0) for a in c) for c in clauses)
                for x in range(1<<n))
        assert sums(weights).get(t,0)==sat
    return 24


def monic_div(a,b):
    a=list(a); q=[0]*(len(a)-len(b)+1)
    while len(a)>=len(b):
        lead=a[-1]; k=len(a)-len(b)
        q[k]=lead
        for j,v in enumerate(b): a[k+j]-=lead*v
        while a and not a[-1]:a.pop()
    assert not any(a)
    return q


def cyclotomic(n,cache):
    if n in cache:return cache[n]
    p=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:p=monic_div(p,cyclotomic(d,cache))
    cache[n]=p
    return p


def det(a):
    a=[r[:] for r in a]
    prev=1; sign=1
    for j in range(len(a)-1):
        i=next((k for k in range(j,len(a)) if a[k][j]),None)
        if i is None:return 0
        if i!=j:
            a[i],a[j]=a[j],a[i];sign=-sign
        p=a[j][j]
        for k in range(j+1,len(a)):
            for t in range(j+1,len(a)):
                a[k][t]=(a[k][t]*p-a[k][j]*a[j][t])//prev
        prev=p
    return sign*a[-1][-1]


def integral_norm(f,L):
    phi=cyclotomic(L,{})
    d=len(phi)-1
    taps=list(bits(f))
    v=[0]*(2*max(taps,default=0)+1)
    for a,b in product(taps,repeat=2):v[a+b]+=1
    v[0]+=4*(1+len(taps)**2)+2
    while len(v)>d:
        c=v[-1]; off=len(v)-len(phi)
        for j in range(d):v[off+j]-=c*phi[j]
        v.pop()
    v += [0]*(d-len(v))
    cols=[]
    for _ in range(d):
        cols.append(v);c=v[-1];v=[0]+v[:-1]
        v=[v[j]-c*phi[j] for j in range(d)]
    return det(cols)


def binaryrank(rows):
    p={}
    for v in rows:
        while v and v.bit_length() in p:v^=p[v.bit_length()]
        if v:p[v.bit_length()]=v
    return len(p)


def ladder(N,steps):
    m=len(steps); size=4*m-2
    adj=[set() for _ in range(size*N)]
    def edge(a,b,s=0):
        for z in range(N):
            i,j=z*size+a,((z+s)%N)*size+b
            adj[i].add(j);adj[j].add(i)
    top=lambda i:2*i
    bot=lambda i:2*m-1+2*i
    for i,s in enumerate(steps):
        edge(top(i),bot(i),s)
        if i<m-1:
            edge(top(i),top(i)+1);edge(top(i)+1,top(i+1))
            edge(bot(i),bot(i)+1);edge(bot(i)+1,bot(i+1))
    # Each perimeter traversal covers a fresh copy of each side.
    per=[]
    for z in range(N):
        per.extend(z*size+i for i in range(2*m-1))
        per.extend(((z+1)%N)*size+i for i in range(size-1,2*m-2,-1))
    assert len(set(per))==len(adj) and all(per[(i+1)%len(per)] in adj[a] for i,a in enumerate(per))
    assert max(map(len,adj))<=3
    rows=[sum(1<<j for j in js)^((len(js)%2)<<i) for i,js in enumerate(adj)]
    return len(adj)-binaryrank(rows)


def determinant_program(n,edges):
    # Each edge is one radix layer. State bits refer only to the current
    # row/column frontier; completed endpoints are removed at their last edge.
    ends={}
    for i,(r,c,_) in enumerate(edges):
        ends[r]=i
        ends[n+c]=i
    if len(ends)!=2*n:
        raise ValueError("an isolated row or column gives the zero determinant")
    old={0:0}; layers=[]; width=1
    for t,(r,c,values) in enumerate(edges):
        vertices=(1<<r)|(1<<(n+c))
        forget=sum(1<<v for v,i in ends.items() if i==t)
        dest={}; edges_t=[]
        for mask,a in old.items():
            options=[(mask,0)]
            if not mask&vertices:
                options += [(mask|vertices,e) for e in values]
            for m,e in options:
                if m&forget!=forget:
                    continue
                b=dest.setdefault(m&~forget,len(dest))
                edges_t.append((a,b,e))
        layers.append(edges_t)
        width=max(width,len(dest))
        old=dest
    layers[-1]=[(a,width-1,e) for a,b,e in layers[-1]]
    return layers,width


def test_determinants(rng):
    checks=0
    for n in (2,3):
        for _ in range(12):
            rc=[(i,i) for i in range(n)]+[(i,j) for i in range(n) for j in range(n)
                                         if i!=j and rng.randrange(2)]
            rng.shuffle(rc)
            edges=[(i,j,[rng.randrange(-2,3) for _ in range(2)]) for i,j in rc]
            layers,w=determinant_program(n,edges)
            terms={(r,c):[3**k*e for e in es] for k,(r,c,es) in enumerate(edges)}
            poly=set()
            for perm in permutations(range(n)):
                for es in product(*(terms.get((i,c),[]) for i,c in enumerate(perm))):
                    poly ^= {sum(es)}
            for h in range(1,5):
                assert radix_zero(layers,w,h)==direct_zero(poly,h)
                checks+=1
    return checks


def main():
    rng=Random(21063); abps=0
    for w in (1,2,3):
        for n in range(1,5):
            for _ in range(12):
                stages=[[(rng.randrange(w),rng.randrange(w),rng.randrange(-5,6))
                         for _ in range(3*w+2)] for _ in range(n)]
                poly=expanded(stages,w)
                for h in range(5):
                    assert radix_zero(stages,w,h)==direct_zero(poly,h)
                    abps+=1
    nt=0
    for cs in ([],[(1,)],[(-1,)],[(1,),(-1,)],[()]):
        f,L,d,C=compile_cyclic(1,cs)
        number=integral_norm(f,L)
        assert number>0
        assert (number&-number).bit_length()-1==gcdbin(f,(1<<L)|1).bit_length()-1
        nt+=1
    graph=0
    for N in (3,5,7,9,11,15):
        for k in range(1,min(4,(N-1)//2)+1):
            taps=sorted({j%N for i in range(1,k+1) for j in (i,-i)})
            steps=[0]+[i for i in taps if i!=1]+[1]
            got=ladder(N,steps)
            assert got==gcdbin(sum(1<<j for j in taps),(1<<N)|1).bit_length()-1
            graph+=1
    print(f"{abps} ordered ABP/character checks, {test_determinants(rng)} matrix determinants, "
          f"{nt} integer primitive norms, "
          f"{test_trace(rng)} explicit relative traces, 5 subset encodings, {graph} Hamiltonian ladders")


if __name__=='__main__':main()
