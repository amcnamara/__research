"""Independent open tables. Explicit local enumeration in centred coordinates."""
from itertools import product, permutations
from collections import Counter
def arcs(n,m):
    return [(j,k) for j in range(n) for k in ((j+1)%n,(j+m)%n)]
def canonical(n,G,e):
    active=[i for i in range(len(G)) if i!=e]
    signs={0:1}
    tree=[]
    for _ in range(n-1):
        i=next(i for i in active if (G[i][0] in signs)^(G[i][1] in signs))
        tree.append(i);signs.update(dict.fromkeys(G[i],1))
    rest=[i for i in active if i not in tree]
    for mask in range(1,1<<len(rest)):
        neg={i for j,i in enumerate(rest) if (mask>>j)&1}
        z=min(neg)
        for b in product(range(3),repeat=len(rest)-1):
            constants=dict(zip([i for i in rest if i!=z],b))
            yield tuple(((-1 if i in neg else 1),constants.get(i,0))for i in range(len(G)))
states=[(a,b,c,d) for a,b,c,d in product(range(3),repeat=4) if (a+b-c-d)%3==0 and (a==b or c==d)]
def compile_table(n,G,e):
    left=[[] for j in range(n)]
    right=[[] for j in range(n)]
    for i,(a,b) in enumerate(G):
        left[a].append(i);right[b].append(i)
    span=[right[i]+left[i] for i in range(n)]
    order=[]
    last=set()
    for k in range(n):
        v=max(set(range(n))-set(order),key=lambda x:len((set(span[x])&last)-{e}))
        order.append(v)
        last.update(span[v])
    # condition already known incident arcs
    steplist=[]
    done=set()
    for v in order:
        ins=[i for i in right[v] if i!=e and i in done]
        outs=[i for i in left[v] if i!=e and i in done]
        targets=[(-i-1 if i in ins else i) for i in ins+outs]
        key=[span[v].index(i)for i in ins+outs]
        free=[(j,i if i!=e or j>=2 else len(G))for j,i in enumerate(span[v]) if j not in key]
        choices={}
        for state in states:
            choices.setdefault(tuple(state[j]for j in key),[]).append([(i,state[j])for j,i in free])
        steplist.append((targets,choices))
        done.update(span[v])
    def table(params):
        rows=[0]*9
        val=[0]*(len(G)+1)
        funcs={-i-1:[(a*x+b)%3 for x in range(3)]for i,(a,b) in enumerate(params)}
        # incoming coefficients act forward, outgoing inverse
        for i,(a,b) in enumerate(params):
            funcs[i]=[(a*(x-b))%3 for x in range(3)]
        def visit(k):
            targets,choices=steplist[k]
            for ls in choices.get(tuple(funcs[i][val[max(i,-i-1)]]for i in targets),()):
                for i,x in ls: val[i]=x
                if k+1<n:visit(k+1)
                else:rows[3*val[e]+val[-1]]+=1
        visit(0)
        return rows
    return table

from checking_the_signed_ternary_square_witness import grid
from finding_a_cover_by_one_ternary_equation_per_square import STATES,identify,perm

def width(w):
    vectors=list(product(range(3),repeat=w))
    k=len(vectors)
    def table(alter):
        T=[]
        for X in vectors:
            Y=[]
            for Z in vectors:
                count=0
                for start in range(3):
                    y=start
                    for c,(x,z) in enumerate(zip(X,Z)):
                        t=(x+y+1-z)%3
                        if (x,y,z,t) not in STATES:
                            break
                        y=-t%3 if c==0 and alter else t
                    else:
                        count+=int(y==start)
                Y.append(count)
            T.append(Y)
        return T
    A=table(True)
    B=table(False)
    for step in range(w-1):
        A=[[sum(x*y for x,y in zip(R,C))for C in zip(*A)]for R in B]
    return [[sum(A[i][j] for i,X in enumerate(vectors) if X[0]==x for j,Z in enumerate(vectors) if Z[0]==z and X[1:]==Z[1:])for x in range(3)] for z in range(3)]



def pairtable(p,q,r):
    # 0 sends its z to open, t to 1.y by p, 1.z to 0.x by q, 1.t to 0.y by r.
    A=[[0]*3 for _ in range(3)]
    for u,v,w,h in STATES:
        for z,t in product(range(3),repeat=2):
            if (q[w],r[h],z,t) in STATES and p[t]==v:
                A[z][u]+=1
    return A
def signs(p):
    return (p[1]-p[0])%3
F=list(permutations(range(3)))


def binary():
    hist=Counter()
    for p,q,r in product(F,repeat=3):
        if len(set(map(signs,(p,q,r))))==1:
            continue
        A=pairtable(p,q,r)
        m=min(sum(map(bool,S)) for S in A+list(zip(*A)))
        hist[m,sum(sum(map(bool,S)) for S in A)]+=1
    B=pairtable((0,1,2),(0,2,1),(1,0,2))
    assert B==[[1,0,0],[1,0,0],[3,1,1]]
    assert hist=={(2,7):108,(1,5):36,(3,9):18}
    print("two cells",B,sorted(hist.items()))


def small():
    G=arcs(5,2)
    for e in (0,1):
        f=compile_table(5,G,e)
        hist=Counter()
        for data in canonical(5,G,e):
            T=f(data)
            sizes=[sum(map(bool,T[i::3])) for i in range(3)]+[sum(map(bool,T[i:i+3])) for i in (0,3,6)]
            hist[min(sizes),sum(sizes)//2]+=1
            if sum(sizes)==10:
                assert e==1 and T==[1,0,0,0,7,6,0,6,7] and data==((1,0),)*6+((-1,0),)*4
        assert sum(hist.values())==2511 and hist[1,5]==e
        print("K5",e,sorted(hist.items()))


def crosscheck():
    from counting_the_zero_indicator_on_an_opened_ternary_arc import circulant
    from both_readings_of_an_open_square_circulant import search
    from random import Random
    rng=Random(79)
    for n in (5,6):
        G=arcs(n,2)
        for e in (0,1):
            f=compile_table(n,G,e)
            for _ in range(80):
                params=[(rng.choice([1,-1]),rng.randrange(3)) for i in G]
                T=circulant(n)
                for i,(a,b) in enumerate(params):
                    j,k=divmod(i,2)
                    for x in range(3):
                        h=3*(6*j+k)+x
                        u,v,g=T[h]
                        T[h]=u,v-v%3+(a*(x-2*k)+b+k)%3,g
                L=[]
                W=search(T,3*e,L)
                A=f(params)
                a,b=params[e]
                wanted=tuple(A[3*((x-2*e)%3)+(a*(y-2*e)+b)%3]
                             for x,y in product(range(3),repeat=2))
                assert L[0][2]==wanted and bool(W)==bool(wanted[0])
                if W:
                    for i in range(3):
                        assert sorted(T[j][i]for j in W)==list(range(6*n))
    print("320 full tables on both arc types")


def previous():
    for n in (3,4):
        T=grid(n)
        sides,E=identify(T,parallel=True)
        assert all(perm(E,6*j+2)==(1,2,0) for j in range(n*n))
        assert all(perm(E,i)==((0,2,1) if i==1 else (0,1,2))
                   for i in range(len(E)) if i%6!=2)
        A=width(n)
        assert A==([[31,63,31],[31,93,31],[31,63,31]] if n==3 else
                   [[2535,820,820],[2517,821,821],[2663,1022,1022]])
        print("opening",n,A,sum(A[i][i]for i in range(3)))


if __name__=="__main__":
    previous()
    binary()
    small()
    crosscheck()
