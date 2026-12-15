"""Exhaustive small controls and full signed position check for the DNF lookup."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from random import Random

from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    Certificate,Stage,first_proof,choose,production,profile,slot,rhs,
    public_rows,receive,decode,verify,split,
)
from visible_clauses_on_two_fixed_demand_matrices import Public


def raw_signed(l,trial,x):
    """Independent full alphabet order, arithmetic, pins and default rows."""
    sparse = {i:(u,v) for i,u,v in trial}
    miss = set()
    n = l.n
    for i,a in enumerate(x):
        assert a in (0,1)
        for shift in range(2,15):
            assert (a-shift)%15
        u,v = sparse.get(i,(2,1))
        if (10*(u+a-2)+6*(v+a-2))%15==0:
            miss.add(i)
    rows = n
    patterns = tuple(product((1,-1),repeat=3))
    for i,j,k in combinations(range(1,n+1),3):
        for a,b,c in patterns:
            t = (2 if a==1 else -1)+(2 if b==1 else -1)+(2 if c==1 else -1)
            u,v = sparse.get(rows,((t+10)%3,(t+10)%5))
            d = a*(x[i-1]-2)+b*(x[j-1]-2)+c*(x[k-1]-2)
            residue = (10*(u+d)+6*(v+d))%15
            expected = ((a==1)==x[i-1])+((b==1)==x[j-1])+((c==1)==x[k-1])
            assert residue==expected+(0 if rows in sparse else 10)
            if residue==0:
                miss.add(rows)
            rows += 1
    assert rows==n+8*comb(n,3)
    return miss


def refusal(l,h,p):
    try:
        receive(l,h,p)
    except ValueError as err:
        return str(err)
    raise AssertionError("unrecognized corruption")


def small_full():
    for n in (8,19,24):
        p = Public(n)
        assert all(slot(n,c)==j for j,c in enumerate(p.clauses))
    stages = (Stage(1,2,1,1,(0,)),)
    l = Certificate(stages,3,1)
    assert l.n==100
    bad,good = (2,2,2),(1,1,1)
    cases = (good,good), (good,bad), (bad,good), (bad,bad)
    yes = {}
    for r in cases:
        z = public_rows(l,r,())
        ans = receive(l,(),z)
        assert set(ans)=={i for i,row in enumerate(r) if row==good}
        for b,x in ans.items():
            assert not raw_signed(l,z[b],x)
            yes[b] = x
    idle = public_rows(l,(bad,bad),())
    failures = []
    for b,x in sorted(yes.items()):
        miss = raw_signed(l,idle[b],x)
        failures.append(len(miss))
        assert miss=={l.n+slot(l.n,c) for c,(a,_,j) in l.banks.items()
                      if (a,j)==(b,0)}
    assert failures==[6,6]
    # All six checked signs have proper output and every inactive entry paid.
    ok = public_rows(l,(good,bad),())
    alias = min(l.n+slot(l.n,c) for c,t in l.banks.items() if t==(0,0,0))
    forged = tuple(tuple(sorted((*trial,(alias,0,2)))) for trial in ok)
    assert refusal(l,(),forged)=="inconsistent copies"
    assert refusal(l,(),(ok[0],idle[1]))=="different activations"
    assert refusal(l,(),ok[::-1])=="wrong marker row"
    tamper = tuple(trial[:1]+((trial[1][0],0,(trial[1][2]+1)%5),)+trial[2:]
                   for trial in ok)
    assert refusal(l,(),tamper)=="unexpected offset"
    print("full",l.n,8*comb(l.n,3),len(l.base),len(l.banks),"four honest two stale",failures,
          "alias row",alias,flush=True)


def evaluate(stages,rows,gadget):
    """Independent direct subset formula with neither repeated indices
    nor a special case when the support becomes dense.
    """
    length = stages[-1].groups*stages[-1].span
    live = [any(all((r>>(gadget*j+v))&1 for r in rows) for v in range(gadget))
            for j in range(length)]
    for h in reversed(stages):
        value = [False]*h.outputs
        for group in range(h.groups):
            def hits(S):
                return all(live[group*h.span+i] for i in S)
            for S in combinations(range(h.span),h.width+1):
                if hits(S):
                    value = [True]*h.outputs
            for S in combinations(range(len(h.z)),h.width):
                j = sum(h.z[s] for s in S)%(h.outputs+1)
                if hits(S) and j<h.outputs:
                    value[j] = True
        live=value
    return live[0]


def masks():
    s=(Stage(1,3,1,1,(0,1)),Stage(1,3,1,3,(0,1,2)))
    l=Certificate(s,3,1)
    assert l.n==493
    good,bad = (6,6,6),(4,4,4)
    counts = Counter()
    words = 0
    for u,block in enumerate(product(range(8),repeat=3)):
        want = evaluate(s,block,1)
        assert want==bool(choose(s,1,block))==bool(first_proof(s,1,block))
        for b in (0,1):
            r = [bad if u%2 else good]*2
            r[b]=block
            trial = public_rows(l,r,())
            valid = receive(l,(),trial)
            assert set(valid)=={i for i,v in enumerate(r) if evaluate(s,v,1)}
            counts[tuple(sorted(valid))]+=1
            words+=len(valid)
    assert counts==Counter({():378,(0,):319,(1,):319,(0,1):8}) and words==654
    print("all pairs with control",l.n, len(l.base),len(l.banks),counts,words,flush=True)
    # Every syntactic single-stage branch, including unused short colors.
    h = Stage(2,4,2,4,(1,2,4))
    d = Certificate((h,),3,2,2)
    st = Counter()
    for g in range(h.groups):
        for s1,s2,s3 in product(range(h.span),repeat=3):
            S = (s1,s2,s3)
            w = d.complete((1,0),0,(g,*S,0,0,0))
            ok = all(any(w[abs(v)-1]==int(v>0) for v in c) for c in d.base)
            assert ok==((g,*S) in set(h.terms(0)))==h.legal(0,S)
            st[ok]+=1
    print("single proof",d.n,st,flush=True)
    return d


def broken_read():
    h = Stage(1,3,1,1,(1,0))
    l = Certificate((h,),3,1)
    bad = ((1,1,1),(0,0,0))
    p = (0,0,0,0,0)
    trial = public_rows(l,bad,())
    assert receive(l,(),trial)=={}
    address = l.lookup[0][2][0]
    assert address==48
    for change,target in ((None,35468),((address,0),3754618)):
        word = l.complete((),0,p,override=change)
        bad_rows = [l.n+slot(l.n,c) for c in l.active(bad)
                    if not any(word[abs(v)-1]==int(v>0) for v in c)]
        assert bad_rows==[target]
        assert not verify(l,(),0,trial[0],word)
        if change:
            exempt = tuple(t for t in trial[0] if t[0]!=target)
            assert verify(l,(),0,exempt,word)
            assert refusal(l,(),(exempt,tuple(t for t in trial[1] if t[0]!=target)))=="missing gate"
        print("corrupted read",l.n,change,target,flush=True)


def arithmetic():
    # Nonempty prefix, top and lower padding, a non-power-of-two final
    # block and address, repeated colors and a reserved last color.
    stages = (Stage(2,3,1,5,(1,2)),Stage(2,4,2,6,(2,4,6)))
    L = Certificate(stages,3,3,2)
    random = Random(341)
    hot = (2**L.length-1,)*3
    classes = Counter()
    for rep in range(32):
        trials = [tuple(random.getrandbits(L.length) for _ in range(L.k)) for _ in range(2)]
        if rep%4==0:
            trials[rep//4%2] = hot
        trial = public_rows(L,trials,(1,0))
        assert decode(L,trial,(1,0))==tuple(trials)
        answer = receive(L,(1,0),trial)
        truth = {i for i,r in enumerate(trials) if evaluate(stages,r,3)}
        assert set(answer)==truth
        for i in truth:
            assert all(any(answer[i][abs(v)-1]==int(v>0) for v in c)
                       for c in L.active(trials))
        classes[tuple(sorted(answer))]+=1
    assert len(classes)==4
    print("arithmetic",L.n,len(L.base),len(L.banks),classes,flush=True)


def sizes():
    for length,expect in [(256,(240,576)),(1024,(930,2160)),(32768,(31680,37828))]:
        p = production(length,2)
        assert tuple(len(h.z) for h in p)==expect
        assert all(h.span//2<len(h.z)<=h.span and max(h.z)<=h.outputs for h in p)
        print("explicit lists",length,expect,flush=True)
    for level in [3,5,9]:
        p = list(profile(1<<120,level))
        source = p[-1][0]*p[-1][1]
        table = max(n*N.bit_length() for g,n,w,N in p)
        copies = prod(w+1 for g,n,w,N in p)
        assert table<source and all(g*n<=next_g**2 for (g,n,w,N),(next_g,*_) in zip(p,p[1:]))
        print("scaled profile, bit lengths only",level,source.bit_length(),table.bit_length(),copies.bit_length())
    for a,b in product(range(80),range(1,120)):
        i,j,k = split(a,b)
        I,J,K = 1<<i,1<<j,1<<k
        assert I*J*K==1<<a
        assert (I*b+J+K)**3 <= 300*((1<<a)*b+b**3)
    print("split controls",80*119)


if __name__=="__main__":
    sizes()
    broken_read()
    arithmetic()
    small_full()
    masks()
