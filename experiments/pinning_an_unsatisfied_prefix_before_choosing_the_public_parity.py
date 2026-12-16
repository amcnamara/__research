"""Find a candidate displacement without a true source word or circuit chart.

All names are one-based. The first s names are a guessed deletion set.
Its width can be guessed too. Only the tests have access to the two words.
"""
from itertools import product
from random import Random
from collections import Counter

from adding_a_local_correction_to_a_public_parity import Cut
from hidden_symmetric_words_on_a_public_noise_table import Alphabet,Pair,parity
from one_public_walk_for_all_constant_correction_sizes import (
    Protected,Schedule,dim,pair_count,satisfied,
)


def propagate(n,rows,assign):
    """Only units in real proper rows. An arbitrary clause order."""
    # Record an unsatisfied-literal event at most once for each position.
    pending=[]
    values=[-1]*(n+1)
    occ=[[] for _ in range(2*n+1)]
    for row in rows:
        for x in row:
            occ[x].append(row)

    def close(v,queue):
        while queue:
            x=queue.pop()
            i=abs(x)
            want=int(x>0)
            if v[i]>=0:
                if v[i]!=want:
                    return
                continue
            v[i]=want
            for row in occ[-x]:
                u=0
                for t in row:
                    if v[abs(t)]<0:
                        if u:
                            break
                        u=t
                    elif v[abs(t)]==int(t>0):
                        break
                else:
                    if not u:
                        return
                    queue.append(u)
        return v

    pending.extend(assign)
    if close(values,pending) is None or -1 not in values[1:]:
        return 0
    i=values.index(-1,1)
    a,b=close(values.copy(),[i]),close(values.copy(),[-i])
    if not a or not b or -1 in a[1:] or -1 in b[1:]:
        return 0
    return int(''.join(str(s^t) for s,t in zip(a[:0:-1],b[:0:-1])),2)


def direction(n,H,s,u):
    return propagate(n,[r for r in H if any(abs(v)>s for v in r)],
                     [i+1 if u>>i&1 else -i-1 for i in range(s)])


def choose(n,H,s,bits):
    d=direction(n,H,s,bits(s))
    a=bits(n)
    if d and not parity(d&a):
        a^=d&-d
    return Cut(a,(),0)


def fixed_word(n,u):
    rows=[]
    for i in range(n):
        v=next(x for x in range(1,n+1) if x!=i+1)
        w=next(x for x in range(1,n+1) if x not in (i+1,v))
        t=-(i+1) if not u>>i&1 else i+1
        for b,c in product([-1,1],repeat=2):
            rows.append((t,b*v,c*w))
    return rows


def sampler(seed=380):
    m=4
    a=4
    field=Alphabet(a)
    modes=Schedule(field.q,[16,8,4,0])
    rng=Random(seed)
    count=m+1+modes.steps*pair_count(m)
    # Public schedule, all five widths on the same coefficient tables.
    witness=13
    while True:
        data=[[rng.randrange(field.q),rng.randrange(1,field.q)] for _ in range(count)]
        R=[rng.randrange(1<<(m+1)) for _ in range(a*(dim(m)+2))]
        F=Protected(m,fixed_word(m,witness),m,R,data,field,modes)
        addr=sum(((witness>>i)&1)<<(i*(F.h+1)) for i in range(a))
        v,w,r=F.direct(addr)
        if v!=w and 0 not in (sum(v),sum(w)):
            break
    observed=Counter()
    for rank in range(a+1):
        # The effective address agrees at the real word in every fit.
        k=F.h+1
        for j in range(a):
            y=((1<<(j+1)) if j<rank else (witness>>j&1))
            for z in R[j*k:j*k+k-1]:
                y^=z
            R[j*k+k-1]=y
        F=Protected(m,fixed_word(m,witness),m,R,data,field,modes)
        n,H=F.full()
        x,y=F.pair(witness)
        assert satisfied(H,x,y)
        true=x^y
        assert true
        H=[tuple(rng.sample(row,3)) for row in H]
        rng.shuffle(H)
        hits=identical=0
        for fake in range(1<<m):
            z=direction(n,H,m,fake)
            a0,a1=F.pair(fake)
            V,W,r=F.direct(F.raw(fake))
            observed[r]+=1
            assert (a0^a1)==z
            assert bool(z)==(V!=W)
            hits+=z==true
            identical+=not z
        assert hits>=1<<(m-rank)
        # Check one actual bounded-clock sample against the two full words.
        cut=choose(n,H,m,rng.getrandbits)
        assert not cut.nonlinear and cut(x)^cut(y)==parity(true&cut.linear)
        print("dummy",n,len(H),rank,hits,identical,flush=True)
    print("modes",sorted(observed.items()),flush=True)


def thresholds():
    # 257-bit comparisons. No lookup over the whole alphabet.
    n=256
    q=1<<n
    m=Schedule(q,[q,q//2,54,53,0])
    F=Pair.__new__(Pair)
    F.rows=[]
    F.ops={}
    F.last=n
    ids=m.flags(F,list(range(1,n+1)))
    for x in (0,1,52,53,54,q//2-1,q//2,q-1):
        bits=[0]+[x>>j&1 for j in range(n)]
        def read(t):
            return bits[abs(t)]^(t<0)
        for i,(op,args) in F.ops.items():
            if op=="fix":
                y=args[0]
            elif op=="and":
                y=read(args[0])&read(args[1])
            else:
                assert op=="xor"
                y=read(args[0])^read(args[1])
            assert i==len(bits)
            bits.append(y)
        assert [bits[j] for j in ids]==[int(t<m[x]) for t in range(len(ids))]
        assert all(any(read(t) for t in c) for c in F.rows)
    print("thresholds",F.last,len(F.rows),flush=True)


if __name__=="__main__":
    thresholds()
    sampler()
