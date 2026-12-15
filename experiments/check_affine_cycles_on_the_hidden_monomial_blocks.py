"""Check the one-time affine restriction on original mixed arrays and tiny lists."""
from hashlib import sha256
from struct import pack
from itertools import combinations,product
from random import Random

from check_horn_deletions_that_change_under_identical_mixed_rows import hidden,masks
from one_initial_affine_support_before_public_parity_search import public

from reducing_aliased_coordinates_of_hidden_horn_constraints import decide as prior,checks
from reducing_aliased_coordinates_of_hidden_horn_constraints import simplify,fixing
from check_horn_deletions_that_change_under_identical_mixed_rows import groups
from check_monomial_components_at_the_hidden_horn_budget import path
from one_initial_affine_support_before_public_parity_search import AffineReader
from dependent_parity_squares_around_one_clause import raw,pair,safe
from check_binary_phases_and_shared_passive_inputs import closure, mixed_examples
from check_hidden_parity_defaults_without_the_rank_loss import elim,gate_polys
from collections import Counter


def pin(x,a,b,c):
    return pair(x,1,a,b,0)+pair(x,1,b,c,0)+pair(x,1,a,c,1)


def chain(m,yes,copies=1,extend=True):
    n,H,B,d,e,f,x = path(m,yes)
    # Replace the private equality a=w_j required by y_j by a path
    # a=w_j=p_j, on the same trigger. The repeated pairs are disjoint.
    for j in range(m if extend else 0):
        y = x[j]<<m
        w = 1<<(5+2*m+2+j)
        H+=pair(y,int(j<m//2),w,1<<n,0)
        n+=1
    H+=pin(d,1<<n,2<<n,4<<n)
    B |= 1<<n
    n+=3
    F=H.copy()
    for _ in range(copies-1):
        extra=pin(d,1<<n,2<<n,4<<n)
        H+=extra
        assert extra[-2][1]==d
        F+=extra[:-2]+extra[-1:]
        n+=3
    z=sum(x[m//2+1:])+(sum(x[m//2:])<<m)
    assert all((s&~B&~(v^z)).bit_count()<=1 for s,v in F)
    assert closure(n,F)[0]==set(H)
    job=AffineReader(n,H)
    assert all((c&B).bit_count()<=1 for c in job.parts)
    assert job.d==9 and job.A.basis==[2*d]
    return job,B,F


def generator(m):
    a,b,c,x=1,2,4,8
    B=a|x
    H=pair(x,1,a,b,0)+pair(x,1,b,c,0)+pair(x,1,a,c,1)
    n=4
    for j in range(m):
        H+=pair(x,0,1<<n,2<<n,0)
        n+=2
    assert all((s&~B&~v).bit_count()<=1 for s,v in H)
    assert closure(n,H)[0]==set(H)
    return n,H,B


def imported(m):
    a,c,h,b = 1,2,4,8
    B=a|h
    H=pair(h,0,a,b,0)+pair(h,0,b,c,0)+pair(h,1,a,c,0)
    F=H.copy()
    for j in range(m):
        t=16<<(2*j)
        w=2*t
        ext=pair(t,1,a,w,0)+pair(t,1,w,c,0)
        diff=pair(t,0,a,c,0)
        H+=ext+diff
        F+=ext+[diff[1]]
    n=4+2*m
    assert closure(n,F)[0]==set(H)
    assert all((s&~B&~v).bit_count()<=1 for s,v in F)
    job=AffineReader(n,H)
    assert all((c&B).bit_count()<=1 for c in job.parts)
    assert job.d==3 and job.A.basis==[6]
    return job,B,F


def connected(m,yes):
    job,B,F=chain(m,yes,6)
    n=job.n
    first_new = 3*m+23
    def lift(w):
        return ((w & ((1<<m)-1))<<first_new) | ((w>>m)<<n)
    C=[]
    for block in groups(m):
        for j,(s,v) in enumerate(block):
            p=lift(s),lift(v)
            C.append(p)
            if j:
                F.append(p)
    H=job.H+C
    e=lift(1<<(4*m))
    B|=e
    n=e.bit_length()
    z=(sum(1<<(5+j) for j in range(m//2+1,m))+
       sum(1<<(5+m+j) for j in range(m//2,m)))
    assert all((s&~B&~(v^z)).bit_count()<=1 for s,v in F)
    assert closure(n,F)[0]==set(H)
    job=AffineReader(n,H)
    assert all((c&B).bit_count()<=1 for c in job.parts)
    assert job.d==9 and job.rank==1
    return job,B,F


def cases():
    for m in (1,7,101):
        n,H,B=generator(m)
        job=AffineReader(n,H)
        assert job.d==3 and job.rank==1 and not job.free
        assert elim(n,gate_polys(n,H))[:2]==("YES",[1,m])
        assert job.trial(2)[0]=="YES"
        other,B,F=imported(m)
        assert list(other.initial())==[0,3]
        assert other.trial(2)[0]=="YES"
        assert checks(n,H)[1]==1 and checks(other.n,other.H)[1]==m+1
    for m in [5,9,25,101]:
        for yes in [False,True]:
            copies = min(24,m+1)
            job,B,F=chain(m,yes,copies)
            verdict="YES" if yes else "NO"
            s,t={},{}
            assert job.trial(5,s)[0]==verdict and s["steps"]==4
            assert checks(job.n,job.H)[1]==copies
            assert safe.decide(job.n,job.H,5,t,cap=8)[0]=="OPEN"
            assert prior(job.n,job.H,5)[0]=="OPEN"
            holes=simplify(job.H,fixing(job.n,job.support,0))
            assert prior(job.n,holes,4)[0]==verdict
            lin=elim(job.n,gate_polys(job.n,job.H))
            assert lin[:2]==("OPEN",[1,4+(m-1)//2])
            print("path",job.n,m,copies,verdict,s["steps"],t["ranks"],lin[:2])
            if m<=25:
                job,B,F=connected(m,yes)
                assert checks(job.n,job.H)[1]==m+6
                assert job.trial(6,s)[0]==verdict
                assert safe.decide(job.n,job.H,6,t,cap=8)[0]=="OPEN"
                assert elim(job.n,gate_polys(job.n,job.H))[0]=="OPEN"
                holes=simplify(job.H,fixing(job.n,job.support,0))
                assert prior(job.n,holes,5)[0]=="OPEN"
                print("connected",job.n,m,verdict,s["steps"],t["ranks"])


def physical(label,n,H,F,B,seed,yes):
    from reading_triangle_components_before_a_physical_pin import emit,observe,value
    N,rows,labels,_ = emit(n,F,2,seed)
    h = sha256()
    for row in rows:
        h.update(pack("<I"+"Q"*len(row),len(row),*row))
    obs = observe(N,rows)
    assert n==len(obs.variables)
    job = AffineReader(n,closure(n,obs.H)[0])
    log = {}
    verdict,w = job.trial(B.bit_count(),log)
    assert verdict==("YES" if yes else "NO")
    old = safe.decide(n,job.H,B.bit_count(),cap=8)[0]
    before = prior(n,job.H,B.bit_count())[0]
    if label in ("path6","joined"):
        assert before=="OPEN" and old=="OPEN"
    if label=="joined":
        assert job.A.basis and job.support.bit_count()==1
        projected=list(job.initial())
        assert len(projected)==1
        holes=simplify(job.H,fixing(n,job.support,projected[0]))
        assert prior(n,holes,B.bit_count())[0]=="OPEN"
        assert elim(n,gate_polys(n,job.H))[0]=="OPEN"
    hx = "-"
    if yes:
        x = obs.lift(w)
        assert not any(value(N,x,r) for r in rows)
        old_bits=sum(x[j]<<i for i,j in enumerate(labels))
        assert all(old_bits&s!=v for s,v in H)
        hx = sha256(x[1:]).hexdigest()
    print(label,yes,N,len(rows),log,old,before,h.hexdigest(),hx)


def original():
    for yes in [False,True]:
        for c in (1,6):
            job,B,F=chain(5,yes,c,extend=(c>1))
            physical("path"+str(c),job.n,job.H,F,B,33146,yes)
        job,B,F=connected(7,yes)
        physical("joined",job.n,job.H,F,B,33146,yes)
    for yes,(n,H,F,B) in list(mixed_examples())[2:]:
        physical("passive ring",n,H,F,B,19866,yes)
    job,B,F=imported(1)
    n=job.n
    N,rows,_ = hidden(n,masks(n,F),343271)
    log=[]
    verdict,w = public(N,rows,B.bit_count(),3,1,log)
    assert verdict=="YES" and not raw.values(rows,raw.point(N,w))
    print("affine print",N,len(rows),w.bit_count(),log)


def audit(job,B,z,totals):
    # Compare every trial with the support projection and visit both
    # sides of every offer certified by the supplied hidden deletion set.
    def visit(P,fixed,value):
        s = job.step(P,fixed,value)
        totals[s.reason or s.answer] += 1
        assert s.answer!="OPEN"
        if s.answer in ("YES","NO"):
            return
        assert len(s.choices)<=2*(job.d+1)+1
        assert not B&P&~s.fixed
        good = [i for i in s.choices if B&i or (i&s.path and B&s.path)]
        assert good
        for i in good:
            c = job.owner[i]
            assert (c&B).bit_count()==1 and not c&P
            for b in [0,1]:
                if i&s.fixed and i&s.value!=i*b:
                    totals["already fixed"] += 1
                    continue
                visit(P|c,s.fixed|i,s.value|i*b)
    S=job.support
    U={v for v in range(1<<job.n) if v&~S==0 and not any(
        (a&(2*v+1)).bit_count()%2 for a in job.A.basis)}
    assert set(job.initial())==U
    for value in U:
        visit(0,S,value)
    totals["initial"] += len(U)
    totals["empty"] += not bool(U)


def generated(seed=124571):
    rng = Random(seed)
    totals = Counter()
    for n in range(4,11):
        for _ in range(720):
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
            job = AffineReader(n,H)
            if not job.rank:
                continue
            totals["max rank"] = max(totals["max rank"],job.rank)
            assert all((c&B).bit_count()<=1 for c in job.parts)
            audit(job,B,z,totals)
            ans,w = job.trial(k)
            sat = {x for x in range(1<<n) if all(x&m!=v for m,v in F)}
            assert (ans=="YES" and w in sat) if sat else (ans=="NO")
            totals["instances"] += 1
            totals["unforced corners"] += len(H)-len(F)
            totals["full "+ans] += 1
    print("true-deletion checks",totals)


if __name__=="__main__":
    cases()
    generated()
    original()
