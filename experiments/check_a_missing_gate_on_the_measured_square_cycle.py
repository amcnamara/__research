"""One linear dependency spread over a long cycle of monomial blocks."""
from itertools import combinations,product
from collections import Counter
from random import Random


from counting_nonlocal_blocks_in_public_parity_search import LocalReader,public
from dependent_parity_squares_around_one_clause import raw,pair,safe
from check_binary_phases_and_shared_passive_inputs import closure
from paying_for_one_hidden_site_on_a_long_forced_parity_path import up
def square(u,v,r,low):
    return (pair(u,1-low,r,2*r,1)+pair(v,1-low,r,2*r,1)
            +pair(r,1,u,v,0)+pair(2*r,1,u,v,0))

def ring(m,j,yes=True,offset=2):
    assert m>=4 and (j is None or 0<=j<m-2)
    Y=[1<<(offset+m+i) for i in range(m)]
    X=[1<<(offset+i) for i in range(m)]
    n=offset+2*m
    a,b,c,y,w=[1<<(n+i) for i in range(5)]
    n+=5
    d=Y[j+1] if j is not None else Y[1]
    B=a|b|c|d
    H=[];F=[]
    z=(w+sum(X[j+1:])+sum(Y[j+1:])) if j is not None else 0
    for i,(u,v) in enumerate(zip(X,X[1:])):
        h=[a,b][i%2]
        r,s=Y[i:i+2]
        M=pair(h,0,u,v,0)+pair(h,0,r,s,0)+pair(h,1,u,r,0)+pair(h,1,v,s,0)
        H+=M
        F+=([M[0]]+M[2:]) if i==j else M
    for u,v in [(X[0],y),(y,Y[0]),(X[-1],w)]+([(w,Y[-1])] if j is not None else []):
        r=1<<n;B|=r;n+=2
        M=square(u,v,r,int(bool(u&z)))
        F+=M;H+=M
    for h in range(8):
        u,v=1<<n,2<<n;n+=2
        M=pair(a,h&1,u,v,0)+pair(b,(h>>1)&1,v,a,0)+pair(c,h>>2,u,a,int(not (yes and h==0)))
        F+=M;H+=M
    assert closure(n,F)[0]==set(H)
    assert all((s&~B&~(v^z)).bit_count()<=1 for s,v in F)
    job=LocalReader(n,H)
    assert all((part&B).bit_count()<=1 for part in job.parts)
    return job,B,F,z,a|b|c,sum(X),d

def defect(job):
    def rank(rows):
        return len(raw.Span(raw.multiply(job.n,2*i+1-b,2*(u|v)+e)
             for i,b,u,v,e in rows).basis)
    return sum(rank(q) for q in job.gates.values())-rank([v for q in job.gates.values() for v in q])


def hidden_gap(job,F):
    listed=set(F)
    mask=loss=0
    for h,rows in job.gates.items():
        whole=[raw.multiply(job.n,2*i+1-b,2*(u|v)+e) for i,b,u,v,e in rows]
        sub=[q for q,row in zip(whole,rows) if all(x in listed for x in pair(*row))]
        if len(raw.Span(sub).basis)<len(raw.Span(whole).basis):
            mask |= job.blocks[h]
            loss+=1
    assert loss<=job.deficit==defect(job)
    return loss,mask


def audit(job,B,F,totals):
    loss,mask=hidden_gap(job,F)
    totals['public positive']+=bool(job.deficit)
    totals['actual positive']+=bool(loss)
    totals['smaller hidden']+=loss<job.deficit
    # Visit every certified choice and every feasible initial sign.
    seen=set()
    def visit(P,fixed,value):
        s=job.step(P,fixed,value)
        if (P,s.fixed,s.value) in seen:
            return
        seen.add((P,s.fixed,s.value))
        totals[s.reason or s.answer]+=1
        assert s.answer!="OPEN"
        if s.answer!="PAY":
            return
        assert not B&P&~s.fixed
        assert len(s.choices)<=2*(job.d+1)+1
        proposals=[]
        for i in s.choices:
            if B&i or (s.path&i and s.path&B):
                proposals.append((i,P|job.owner[i]))
            if i&~s.fixed and (i&mask or (s.path&i and s.path&mask)):
                proposals.append((i,P))
        assert proposals
        for i,p in proposals:
            for b in (0,1):
                if i&s.fixed and i&s.value!=i*b:
                    continue
                forced=up(job.H,s.fixed|i,s.value|i*b)
                if forced is None:
                    continue
                assert not B&p&~forced[0]
                if p==P:
                    assert mask&forced[0]&~s.fixed
                    totals["extra"]+=1
                visit(p,*forced)
    visit(0,0,0)
    return loss


def generated(seed=317046):
    rng = Random(seed)
    totals = Counter()
    for n in range(4,11):
        for _ in range(390):
            k = rng.randrange(1,min(n-1,5))
            wild = rng.sample(range(n),k)
            B = sum(1<<i for i in wild)
            label = [rng.randrange(k+1) for j in range(n)]
            for j,i in enumerate(wild):
                label[i] = j
            z = rng.getrandbits(n)
            selected = {}
            options = []
            for i in range(n):
                for j,h in combinations(range(n),2):
                    if i in (j,h) or label[j]!=label[h]:
                        continue
                    for b,e in product(range(2),repeat=2):
                        G = pair(1<<i,b,1<<j,1<<h,e)
                        A = [(m,v) for m,v in G if (m&~B&~(z^v)).bit_count()<=1]
                        if A:
                            options.append((G,A))
            rng.shuffle(options)
            Q = raw.Span([])
            F = []
            for full in [True,False]:
                for G,A in options:
                    scope = G[0][0]
                    if scope in selected or (len(A)==2)!=full:
                        continue
                    i,arms = next(iter(raw.links(n,G).items()))
                    b = int(bool(arms[1]))
                    row = raw.multiply(n,2*i+1-b,arms[b][0])
                    if full:
                        if rng.random()>.62:
                            continue
                        Q = raw.Span(Q.basis+[row])
                    elif Q.residue(row):
                        continue
                    selected[scope] = G
                    F.extend(A)
            H = [row for G in selected.values() for row in G]
            if closure(n,F)[0]!=set(H):
                continue
            rng.shuffle(H)
            job = LocalReader(n,H)
            totals["max rank"] = max(totals["max rank"],job.rank)
            assert all((c&B).bit_count()<=1 for c in job.parts)
            loss = audit(job,B,F,totals)
            ans,w = job.trial(k,missing=loss)
            sat = {x for x in range(1<<n) if all(x&m!=v for m,v in F)}
            assert (ans=="YES" and w in sat) if sat else (ans=="NO")
            totals["instances"] += 1
            totals["unforced corners"] += len(H)-len(F)
            totals["full "+ans] += 1
    print("true-deletion checks",totals)


def trap(offset=2):
    t,y,u,v,r,s=[1<<(offset+j) for j in range(6)]
    B=u|r
    q=offset+6
    H=(pair(u,1,t,y,0)+pair(v,1,t,y,0)+pair(t,0,u,v,0)+pair(y,1,u,v,0)
       + square(u,v,r,0))
    assert H[4][1]==u
    for i,b in [(t,1),(u,0),(r,0)]:
        H+=pair(i,b,1<<q,2<<q,0)
        q+=2
    F=H[:4]+H[5:]
    assert closure(q,F)[0]==set(H)
    assert all((m&~B&~v).bit_count()<=1 for m,v in F)
    job=LocalReader(q,H)
    return job,B,F


def layout_control(obs,N,rows,labels,orig,F,m,j,yes,seed):
    # The test alone reconstructs the writer permutation. Verify on the
    # received rows that replacing any one of the interior omissions by any
    # other is a reversible row sum plus the identical slack basis change.
    from math import comb
    from reading_triangle_components_before_a_physical_pin import linear_row,monomial
    names=list(range(1,N+1))
    Random(seed).shuffle(names)
    a,b,r=names[:3]
    assert names[3:3+orig.n]==labels and a==obs.a
    base=N-8*comb(orig.n,3)
    t=names[base]
    p=labels[2]
    slots={sum(1<<i for i in J): base+8*h for h,J in enumerate(combinations(range(orig.n),3))}
    order={1<<k:1<<obs.variables.index(v) for k,v in enumerate(labels)}
    flat={mask:k for k,mask in obs.masks.items()}
    flat[0]=a
    def address(mv):
        scope,corner=mv
        return names[slots[scope]+sum(1<<i for i,k in enumerate(raw.bits(scope)) if corner>>k&1)]
    def tail(mv):
        scope,corner=mv
        support=set()
        x=scope^corner
        while True:
            support.add(flat[sum(order[1<<k] for k in raw.bits(x|corner))])
            if not x:
                return linear_row(support,a,p,t)
            x=(x-1)&(scope^corner)
    # Exclude the final eight control triangles.
    cycle=orig.H[:-48]
    missing,=set(cycle)-set(F)
    star=monomial(N,r,t)
    polar={monomial(N,r,address(key)):key for key in cycle}
    assert star not in polar and len(cycle)==len(polar)==8*m+24
    actual={}
    for row in rows:
        for u in row:
            if u in polar:
                actual[polar[u]]=set(row)
    assert len(actual)==len(cycle)
    union=set()
    source={}
    for key in cycle:
        A={monomial(N,r,address(key)),star}
        source[key]=A
        assert actual[key]==A^(set() if key==missing else tail(key))
        union^=A
    def total():
        ans=set()
        for row in actual.values():
            ans^=row
        return ans
    actual[missing]=total()
    before=source[missing]
    source[missing]=union
    assert actual[missing]==union^tail(missing)
    for loc in range(m-2):
        other,_,G,*_=ring(m,loc,yes)
        assert other.H==orig.H
        k,=set(cycle)-set(G)
        trial=dict(actual)
        trial[k]=total()
        changed=dict(source)
        changed[k]=before
        assert all(trial[a]==(changed[a]^(tail(a) if a in G else set())) for a in cycle)
    print("slack comparisons",len(cycle),m-2)


from hashlib import sha256
from struct import pack
from one_initial_affine_support_before_public_parity_search import AffineReader
from reading_triangle_components_before_a_physical_pin import emit,observe,value


def physical(m,j,yes):
    orig,B,F,z,abc,X,d=ring(m,j,yes)
    n=orig.n
    N,rows,labels,_ = emit(n,F,2,9125)
    h = sha256()
    for row in rows:
        h.update(pack("<I"+"Q"*len(row),len(row),*row))
    obs=observe(N,rows)
    assert n==len(obs.variables)
    if j is not None:
        layout_control(obs,N,rows,labels,orig,F,m,j,yes,9125)
    H=closure(n,obs.H)[0]
    job=LocalReader(n,H)
    assert job.deficit==int(j is not None) and job.free==m
    logs=[]
    for t in (0,job.deficit):
        q={}
        ans,w=job.trial(B.bit_count(),q,missing=t)
        logs.append((ans,q['steps']))
    assert ans==('YES' if yes else 'NO')
    alt={'steps':None,'assignments':None}
    if m<=9:
        verdict,_=AffineReader(n,H).trial(B.bit_count(),alt)
        assert verdict==ans
        if not yes:
            assert alt['assignments']==1<<m
    hx="-"
    if yes:
        x=obs.lift(w)
        assert not any(value(N,x,r) for r in rows)
        restored=sum(x[j]<<i for i,j in enumerate(labels))
        assert all(restored&s!=v for s,v in orig.H)
        hx=sha256(x[1:]).hexdigest()
    print("mixed",m,j,yes,N,len(rows),logs,q['path_size'],alt['steps'],alt['assignments'],h.hexdigest(),hx)


def physical_trap():
    orig,B,F=trap()
    for seed in (0,):
        N,rows,labels,_=emit(orig.n,F,2,seed)
        obs=observe(N,rows)
        H=sorted(closure(orig.n,obs.H)[0])
        job=LocalReader(orig.n,H)
        pre={}
        ans,_=job.trial(2,pre,missing=0)
        if ans=='OPEN':
            log={}
            verdict,w=job.trial(2,log)
            assert verdict=="YES"
            x=obs.lift(w)
            assert not any(value(N,x,r) for r in rows)
            print("trap",seed,N,len(rows),pre,log,sha256(x[1:]).hexdigest())
            return
    raise AssertionError("no missed input")



def measured():
    for m in [5,8,31]:
        for j in dict.fromkeys((None,0,m//2,m-3)):
            for yes in (False,True):
                job,B,F,z,abc,X,d=ring(m,j,yes)
                assert job.d==9 and job.free==m and job.rank==m+2
                loss,bad=hidden_gap(job,F)
                assert loss==job.deficit==int(j is not None)
                log={}
                ans,x=job.trial(B.bit_count(),log)
                assert ans==("YES" if yes else "NO")
                if not yes:
                    continue
                assert all(x&s!=v for s,v in F)
                P=sum(job.owner[1<<i] for i in raw.bits(abc))
                node=job.step(P,abc,0)
                if j is None:
                    assert node.answer=="YES"
                    continue
                assert node.path==X and not B&(sum(node.choices)|X)
                assert bad&X and not bad&X&node.fixed
                for i in node.choices:
                    for t in (0,1):
                        f=up(job.H,node.fixed|i,node.value|i*t)
                        assert f and not f[0]&d
                for idx in raw.bits(X):
                    i=1<<idx
                    for t in (0,1):
                        f=up(job.H,node.fixed|i,node.value|i*t)
                        assert f and f[0]&X==X and (f[0]&~node.fixed)&bad
                print("indirect",m,j,X.bit_count(),loss,len(node.choices),log["steps"])


def general():
    from check_affine_cycles_on_the_hidden_monomial_blocks import imported
    from check_horn_deletions_that_change_under_identical_mixed_rows import hidden,masks
    job,B,F=imported(1)
    N,rows,_=hidden(job.n,masks(job.n,F),343271)
    logs=[]
    ans,x=public(N,rows,B.bit_count(),3,logs)
    assert ans=="YES" and not raw.values(rows,raw.point(N,x))
    print("general",N,len(rows),logs)


if __name__=="__main__":
    measured()
    generated()
    general()
    physical_trap()
    for m in (5,31):
        for j in (None,m//2):
            for yes in (False,True):
                physical(m,j,yes)
