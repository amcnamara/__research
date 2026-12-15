"""Independent regional pruning and minimax checks for power-tag parity."""
from fractions import Fraction as F
from itertools import product
from random import Random

from a_weighted_prefix_for_forced_odd_power_masks import (
    c, fee, parity, regional_fee, regional_size, weights,
)
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify


def rank(xs):
    vs = list(xs)
    steps = 0
    while any(vs):
        top = max(vs)
        i = top.bit_length()
        vs = [v ^ top if v.bit_length() == i else v for v in vs]
        steps += 1
    return steps


def actual(tags, T):
    return F(2,1 << rank(tags[x] for x in T)) if T else F(0)


def budget():
    # Optimize over all tree splits of a given number of selected leaves.
    for d in range(1,9):
        for t in sorted({3,8,15,1 << (d-1) if d >= 2 else 2}):
            w=weights(d,t)
            A=[F(0),w[-1]]
            for j in range(d-1,-1,-1):
                N=len(A)-1
                A=[F(0)]+[w[j]*fee(h,t)
                          + max((A[a]+A[h-a])/2 for a in range(max(0,h-N),min(h,N)+1))
                          for h in range(1,2*N+1)]
                assert all(A[1 << i]==1-sum(c(i+j-l,t)*w[l] for l in range(j))
                           for i in range(d-j+1))
            assert max(A)==1
            for i in range(d+1):
                assert sum(c(i-j,t)*v for j,v in enumerate(w))==1
                assert sum(c(j-i,t)*w[d-j] for j in range(d+1))==1
        print("untruncated",d,1/sum(w) if d<=4 else float(1/sum(w)))
    for d in (100,1000):
        t=(d+1).bit_length()**2-1
        w=weights(d,t)
        print("large",d,t,"normalized",float(d/sum(w)),
              max(v.denominator.bit_length() for v in w))


def graph(d,q,T,W):
    return {t | sum(W[i,t >> i & 1] << (d+q*i) for i in range(d)) for t in T}


def available(d,j,a,W):
    return {key:value for key,value in W.items()
            if key[0]>=j or key[1]==(a >> key[0] & 1)}


def retained(X,Filt):
    return {x for x in X if any(all(parity(m&x)==b for m,b in eqs) for eqs in Filt)}


def every_set():
    d,q = 4,1
    n=d*(q+1)
    t=n.bit_length()**2-1
    W={(i,b): (i+b)%2 for i in range(d) for b in range(2)}
    X=graph(d,q,range(1 << d),W)
    tags={x: Alphabet(n).tag(x,t) for x in X}
    assert rank(tags.values())==len(tags)
    w=weights(d,t)
    # Fully enumerate all subsets of the graph. Tabulate ranks separately on
    # every interval by bottom-up sums after reversing the prefix order.
    power, raw = [F(0),w[-1]], [F(0),w[-1]]
    levels=[(power,raw)]
    for j in range(d-1,-1,-1):
        u,v=levels[-1]
        p,r=[],[]
        block=sorted(X,key=lambda x: int(format(x % 16,"04b")[::-1],2))[:1 << (d-j)]
        for h,l in product(range(len(u)),repeat=2):
            z=h*len(u)+l
            T=[x for i,x in enumerate(block) if z >> i & 1]
            a=actual(tags,T)
            b=actual({x:2*x+1 for x in T},T)
            assert a==fee(len(T),t)
            p.append(w[j]*a+(u[h]+u[l])/2)
            r.append(w[j]*b+(v[h]+v[l])/2)
        levels.append((p,r))
    assert max(p)==1 and max(r)>1
    print("depth four",len(p),max(p)/sum(w),max(r)/sum(w))


def random_systems():
    rng=Random(1800)
    checked=hits=truncated=0
    for d,q in [(3,2),(5,1),(7,2)]:
        W={(i,b): rng.getrandbits(q) for i in range(d) for b in range(2)}
        n=d*(q+1)
        A=Alphabet(n)
        t=n.bit_length()**2-1
        X=graph(d,q,range(1<<d),W)
        tags={x:A.tag(x,t) for x in X}
        for trial in range(13):
            Filt=[[(rng.getrandbits(n), rng.randrange(2)) for _ in range(1+i%6)]
                  for i in range(trial)]
            if trial==12:
                Filt.append([])
            if Filt:
                Filt += [Filt[0]]*11 + [[(0,1)]]
            Y=retained(X,Filt)
            for j in range(d+1):
                for a in range(1<<j):
                    partial=available(d,j,a,W)
                    T={x for x in Y if x%(1<<j)==a}
                    assert len(partial)==2*d-j
                    s=regional_size(d,q,j,a,partial,Filt,2)
                    assert s==min(len(T),2)
                    b=regional_fee(d,q,j,a,partial,Filt,t)
                    assert b==fee(len(T),t)
                    assert 0<=actual(tags,T)-b<=F(1,1 << (2*t-1))
                    hits += s==1
                    checked+=1
                    truncated+=len(T)>2*t
    print("regions, unique, saturated",checked,hits,truncated)


def paired():
    # Slot E[i,b] is a q-bit truth table with one witness, or identically zero.
    # The tested transformation reads each byte. No witness of a designated
    # slot appears in the regional intersection algorithm.
    d,q=4,1
    W={(i,b): (b ^ (i&1)) for i in range(d) for b in range(2)}
    E={slot:1<<x for slot,x in W.items()}
    w=weights(d,8)
    values=[F(0) for _ in range(1+d)]
    for j in range(d+1):
        for a in range(1<<j):
            P=available(d,j,a,W)
            designated=[(i,1^(a >> i & 1)) for i in range(j)]
            for step in range(d+1):
                source=E.copy()
                source.update({key:0 for key in designated[:step]})
                absent=[(i,s) for (i,s),v in source.items() if not v]
                if not absent:
                    Fs=[[(1 << i,0) for i in range(2,d)]]*17
                else:
                    chosen=sum((1-s) << i for i,s in absent)
                    Fs=[[(1 << i, chosen >> i & 1) for i in range(d)]]*23
                x=regional_fee(d,q,j,a,P,Fs,8)
                if step>=j:
                    live={t for t in range(1<<d)
                          if all(source[i,t >> i & 1] for i in range(d))}
                    Y=retained(graph(d,q,live,W),Fs)
                    assert x==fee(len(Y),8)
                values[step]+=x*w[j]/(1<<j)
    assert values[0]==1 and values[-1]>1 and sum(
        b-a for a,b in zip(values,values[1:]))==values[-1]-1
    print("unconditional weighted score by hybrid",*(x/sum(w) for x in values))


def signed():
    # Six original names with d=q+2=3, no extra source names.
    d,q=3,1
    W={(i,b): b^(i&1) for i in range(d) for b in range(2)}
    X=graph(d,q,range(1 << d),W)
    checked=0
    for T in ({0,1,2,3},{1,4,7},{5},set()):
        # Exclude each wrong local graph value, padded by the next tag bit.
        source=[]
        for i,b,pad in product(range(d),range(2),range(2)):
            source.append(((-1)**b*(i+1), (-1)**(1-W[i,b])*(d+i+1),
                           (-1)**pad*((i+1)%d+1)))
        for t in set(range(1 << d))-T:
            source.append(tuple((-1)**(t >> i & 1)*(i+1) for i in range(d)))
        p=HashBody(6,source)
        valid=sorted(x for x in X if x%8 in T)
        assert [x for x in range(64) if p.verified(x)]==valid
        # Pick a full-rank set of output coordinates. Enumerating masks
        # on those bits gives exactly the same joint law on the live words.
        labels=[p.field.tag(x,p.t) for x in valid]
        axes=[]
        vs=[]
        for bit in range(p.D):
            column=sum((y >> bit & 1)<<i for i,y in enumerate(labels))
            if rank(vs+[column])>len(vs):
                vs.append(column)
                axes.append(bit)
        assert len(axes)==len(valid)
        tally=[0,0,0,0]
        for code,z in product(range(1<<len(axes)),range(2)):
            mask=sum(1<<i for j,i in enumerate(axes) if code>>j&1)
            h=p.history(0,4,[0]*(p.q-1),mask,z)
            arms=public_rows(p,None,h)
            answers=set()
            for x in valid:
                for b in range(2):
                    ok=verify(p,h,b,arms[b],p.complete(h,b,[x]))
                    assert ok==(b==z^parity(mask&p.field.tag(x,p.t)))
                    checked+=1
                    if ok:
                        answers.add(b)
            tally[sum(1<<b for b in answers)]+=1
        assert tally[1]==tally[2] and F(sum(tally[1:3]),sum(tally))==fee(len(T),p.t)
        print("sparse body",p.n,len(p.base),"retained",len(T),"signed counts",tally)
    print("verified full marked words",checked)


if __name__=="__main__":
    budget()
    every_set()
    random_systems()
    paired()
    signed()
