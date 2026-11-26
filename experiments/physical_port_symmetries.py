"""Construct graph witnesses for local order-three symmetries and check physical unit-group orbits."""
from collections import deque
from itertools import combinations
from random import Random

from charged_profile_packing import affine, dot, span
from shortened_css_readouts import legal, q, state, symp


def linsum(cols, mask):
    z = 0
    while mask:
        t = mask & -mask
        z ^= cols[t.bit_length()-1]
        mask ^= t
    return z


def echelon(words):
    piv = {}
    for w in words:
        while w:
            i = w.bit_length()-1
            if i not in piv:
                piv[i] = w
                break
            w ^= piv[i]
    return sorted(piv.values())


def has(cols,w):
    for g in reversed(echelon(cols)):
        w = min(w, w^g)
    return w == 0


def orth(cols,n):
    mask=(1<<n)-1
    return affine([(((w&mask)<<n)|(w>>n),0) for w in cols],2*n)[1]


def pairwise(mat,n,w):
    a,b=w&((1<<n)-1),w>>n
    x=y=0
    for i,M in enumerate(mat):
        h=((a>>i)&1)|(((b>>i)&1)<<1)
        x|=dot(M&3,h)<<i
        y|=dot(M>>2,h)<<i
    return x | (y<<n)


def action(mat,w):
    n=len(mat);f=(1<<(2*n))-1
    return f^pairwise(mat,n,w^f)


def inverse(mat):
    return [next(t for t in range(16) if all(
        pairwise([t],1,pairwise([m],1,x))==x for x in (1,2))) for m in mat]


def lowrank_graph_witness(a,K,n,failure_cut=None):
    """Normalize an even affine defect <=2 fiber and run the induced-even path oracle."""
    S=echelon(K)
    assert len(S)>=n-2 and not q(a,n)
    L=S[:]
    while len(L)<n:
        reps=[]
        for w in orth(L,n):
            if not has(L+reps,w):reps.append(w)
        z=next(w for w in span(0,reps) if w and not q(w^a,n))
        L=echelon(L+[z])
    maps=[9]*n  # row encoding 01,10
    for _ in range(n):
        transformed=[pairwise(maps,n,w) for w in L]
        mask=(1<<n)-1
        ker=affine([(sum(((w>>i)&1)<<j for j,w in enumerate(transformed)),0)
                    for i in range(n)],len(L))[1]
        if not ker:break
        h=linsum(transformed,ker[0])>>n
        i=(h&-h).bit_length()-1
        maps[i]=6 if maps[i]==9 else 9
    def graph_rows(chart):
        B=[pairwise(chart,n,w) for w in L]
        constraints=[sum(((w>>i)&1)<<j for j,w in enumerate(B)) for i in range(n)]
        return [linsum(B,affine([(r,int(i==j)) for i,r in enumerate(constraints)],n)[0])>>n
                for j in range(n)]
    rows=graph_rows(maps)
    for i,r in enumerate(rows):
        if r>>i&1:
            M=maps[i]
            maps[i]=(M&3)|(((M>>2)^(M&3))<<2)
    rows=graph_rows(maps)
    x0=action(maps,a)&((1<<n)-1)
    sx=[pairwise(maps,n,w)&((1<<n)-1) for w in S]
    P=affine([(w,0) for w in sx],n)[1]
    target=sum(dot(x0,r)<<j for j,r in enumerate(P))
    colors=[sum(((r>>i)&1)<<j for j,r in enumerate(P)) for i in range(n)]
    if not target:
        x=0
    elif target in colors:
        x=1<<colors.index(target)
    else:
        if len(P)!=2:return None
        v,w=sorted({1,2,3}-{target})
        X=[i for i in range(n) if colors[i]==v]
        Y=[i for i in range(n) if colors[i]==w]
        edge=next(((i,j) for i in X for j in Y if not rows[i]>>j&1),None)
        if edge:
            x=sum(1<<i for i in edge)
        else:
            pred={i:None for i in X}
            todo=deque(X)
            end=None
            while todo and end is None:
                i=todo.popleft()
                for j in range(n):
                    if not rows[i]>>j&1 or {colors[i],colors[j]}=={v,w} or j in pred:
                        continue
                    pred[j]=i
                    if j in Y:
                        end=j
                        break
                    todo.append(j)
            if end is None:
                if failure_cut is not None:
                    failure_cut.append(sum(1<<i for i in pred))
                return None
            x=0
            while end is not None:
                x|=1<<end
                end=pred[end]
    witness=action(inverse(maps),x|(linsum(rows,x)<<n))
    assert legal(witness,n) and has(S,witness^a)
    return witness


def orbit_hit(K,w,mat):
    n=len(mat)
    v=action(mat,w)
    assert not has(K,v^w) and q(w,n)==q(v,n)==0
    z=lowrank_graph_witness(w,K+[w^v],n)
    if z is None:return None
    if not has(K,z^w):
        z=action(inverse(mat),z)
    assert has(K,z^w) and legal(z,n)
    return z


# F4 elements 0, 1, omega, omega+1 in the two physical component bits.
mul=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def physical(v):
    n=len(v)
    return sum((u&1)<<i for i,u in enumerate(v)) | (sum((u>>1)<<i for i,u in enumerate(v))<<n)


def hermitian(u,v):
    x=0
    for a,b in zip(u,v):
        x^=mul[a][mul[b][b]]
    return x


def unitary_code(t,rng):
    m=t+3
    A=[[int(i==j) for j in range(m)] for i in range(t)]
    for _ in range(5*m):
        h=[rng.randrange(4) for _ in range(m)]
        if hermitian(h,h):continue
        for i,r in enumerate(A):
            c=hermitian(r,h)
            A[i]=[u^mul[c][v] for u,v in zip(r,h)]
    return [[int(i==j) for j in range(t)]+a for i,a in enumerate(A)]


def expand(G):
    return echelon(physical([mul[a][v] for v in w]) for w in G for a in (1,2))


def directions(K,n):
    R=[]
    for w in orth(K,n):
        if not has(K+R,w):R.append(w)
    assert len(R)==6
    return R


def profile(G, crosscheck=True):
    n=len(G[0]);K=expand(G); R=directions(K,n); f=(1<<(2*n))-1
    assert all(not symp(v,w,n) for v in K for w in K)
    mat=[14]*n # omega*x: x'=y, y'=x+y
    counts=[0,0]
    for u in span(0,R):
        w=f^u
        if q(w,n):continue
        result=orbit_hit(K,w,mat)
        if crosscheck:assert (result is not None)==any(legal(w^k,n) for k in span(0,K))
        counts[int(result is not None)]+=1
    assert sum(counts)==36 and counts[0]%3==0
    return counts


def algebra(K,n):
    dual=affine([(w,0) for w in K],2*n)[1]
    constraints=[]
    for k in K:
        for h in dual:
            row=0
            for i in range(n):
                x=state(k,i,n);y=state(h,i,n)
                row|=((x if y&1 else 0)|((x if y&2 else 0)<<2))<<(4*i)
            constraints.append((row,0))
    return affine(constraints,4*n)[1]


def multiply(a,b):
    return sum(((pairwise([a],1,pairwise([b],1,1<<j))>>i)&1)<<(2*i+j)
               for i in range(2) for j in range(2))


def tiny_ideals(A):
    all_spaces={frozenset({0})}
    pending=list(all_spaces)
    while pending:
        space=pending.pop()
        for v in A-space:
            result=frozenset(space|{z^v for z in space})
            if result not in all_spaces:
                all_spaces.add(result)
                pending.append(result)
    ideals=[I for I in all_spaces if len(I)<len(A) and all(
        multiply(x,y) in I and multiply(y,x) in I for x in A for y in I)]
    return [I for I in ideals if not any(I<J for J in ideals)]


def unit_generators(K,n):
    E=algebra(K,n)
    local=lambda w,i:(w>>(4*i))&15
    mats=lambda w:[local(w,i) for i in range(n)]
    factors={}
    for i in range(n):
        points=[local(w,i) for w in E]
        A=span(0,points)
        for I in tiny_ideals(A):
            ann=affine([(s,0) for s in I],4)[1]
            pull=[sum(dot(s,p)<<j for j,p in enumerate(points)) for s in ann]
            identity=frozenset(span(0,pull))
            factors.setdefault(identity,(A,I,ann,pull))
    all_equations=[r for _,_,_,pull in factors.values() for r in pull]
    J=affine([(r,0) for r in all_equations],len(E))[1]
    ident=sum(9<<(4*i) for i in range(n))
    generators=[mats(ident^linsum(E,j)) for j in J]
    for label,(A,I,ann,pull) in factors.items():
        units={min(a^j for j in I) for a in A if any(
            multiply(a,b)^9 in I and multiply(b,a)^9 in I for b in A)}
        for u in units:
            eq=[]
            for s,(_,_,forms,rows) in factors.items():
                eq.extend((r,dot(h,u if s==label else 9)) for h,r in zip(forms,rows))
            result=affine(eq,len(E))
            assert result is not None
            candidate=mats(linsum(E,result[0]))
            assert all(multiply(m,i)==9 for m,i in zip(candidate,inverse(candidate)))
            generators.append(candidate)
    return E,generators


def test_units():
    rng=Random(2841)
    cases=unit_count=0
    for n in range(1,5):
        for _ in range(5):
            A=[0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2):
                    A[i]|=1<<j;A[j]|=1<<i
            K=[]
            for i in range(n):
                if rng.randrange(3):
                    K.append((1<<i)|(A[i]<<n))
            E,gen=unit_generators(K,n)
            if len(E)>13:continue
            actual={tuple((w>>(4*i))&15 for i in range(n)) for w in span(0,E)
                    if all(((w>>(4*i))&15) in (6,7,9,11,13,14) for i in range(n))}
            group={tuple([9]*n)}
            pending=list(group)
            while pending:
                h=pending.pop()
                for g in gen:
                    v=tuple(multiply(x,y) for x,y in zip(g,h))
                    if v not in group:
                        group.add(v);pending.append(v)
            assert group==actual
            cases+=1;unit_count+=len(group)
    return cases,unit_count


def shared(K,n,side):
    mask=side|(side<<n)
    return len(echelon(w&mask for w in K))+len(echelon(w&~mask for w in K))-len(K)


def graph_shortening(rows,P):
    n=len(rows)
    return echelon(x|(linsum(rows,x)<<n) for x in affine([(p,0) for p in P],n)[1])


def literal_missing(K,n):
    words=span(0,K)
    return [w for w in span(0,directions(K,n)) if not q(w,n)
            and not any(legal(w^u,n) for u in words)]


def split_cases():
    rng=Random(658)
    count=0
    for n in range(3,8):
        for _ in range(12):
            rows=[0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2):
                    rows[i]|=1<<j
                    rows[j]|=1<<i
            P=[]
            while len(P)<3:P=echelon(P+[rng.randrange(1<<n)])
            K=graph_shortening(rows,P)
            for a,b in combinations(literal_missing(K,n),2):
                cuts=[]
                assert lowrank_graph_witness(a,K+[a^b],n,cuts) is None
                side,=cuts
                assert 0<side<(1<<n)-1 and shared(K,n,side)<=1
                assert shared(echelon(K+[a^b]),n,side)==0
                count+=1
    assert count
    return count


def strict_cases():
    G=[[1,0,0,2,2,3,1,2,0],[0,1,0,2,2,1,0,3,3],[0,0,1,1,2,0,3,2,3]]
    K=expand(G)
    n=9
    assert len(algebra(K,n))==2
    cut_minima=[min(shared(K,n,s) for s in range(1<<n) if s.bit_count()==i)
                for i in range(1,5)]
    assert cut_minima==[2,4,4,6] and profile(G)==[0,36]
    decomposed=[[1,0,0,2,2,1,0,0,0],[0,1,0,0,0,0,2,3,3],[0,0,1,1,2,2,0,0,0]]
    assert profile(decomposed)==[6,30]
    for i in range(n):assert len({state(k,i,n) for k in span(0,expand(decomposed))})==4
    A=[118,225,57,84,205,135,27,50]
    K=graph_shortening(A,[54,186,13])
    missing=literal_missing(K,8)
    assert missing==[55371] and len(algebra(K,8))==1
    assert min(shared(K,8,s) for s in range(256) if 2<=s.bit_count()<=6)==3
    return cut_minima,missing


if __name__=='__main__':
    rng=Random(93034)
    for t in range(1,5):
        G=unitary_code(t,rng)
        print('sample',t,G,profile(G))
    print('unit groups and exact physical units checked',test_units())
    print('cuts physically recovered from pairs of missing labels',split_cases())
    print('strict nine-site cut minima and eight-site missing representative',strict_cases())
    print('27-site seed 1940, missing and attained',profile(unitary_code(12,Random(1940)),False))
