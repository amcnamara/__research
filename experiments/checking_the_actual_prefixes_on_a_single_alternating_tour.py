"""Test both signed prefixes, principal predictions, impulses and full words."""

from collections import Counter
from itertools import combinations, product

from checking_the_signed_ternary_square_witness import (
    Random, printed_rows, transformed, force, score, Selector, probe, Field,
    calls, controls, packet)
from separating_two_arcs_by_a_centred_ternary_change import neg
from sweeping_the_first_chord_visits_for_a_prescribed_arc import (
    read, visits, response, rotations, f)
from testing_two_first_visits_on_a_single_tour import two, simple, read as second
from looking_for_a_visible_kernel_in_one_ternary_basis import read as earlier, bits
from retaining_one_common_cell_across_a_signed_four_cut import shore

A=[22,13,4,1,6,11,24,21,10,17,12,7,14,19,25,5,18,23,20,15,0,3,2,9,8,16]
B=[20,23,22,1,12,15,2,5,4,7,18,21,8,11,10,13,0,3,14,17,16,19,6,9]
CLOSED=[16,19,18,1,0,3,2,5,14,17,6,9,8,11,10,13,12,15,4,7]
SMALL=[12,15,10,13,14,1,2,5,0,3,6,9,4,7,8,11]

def slots(a):
    return [(*a[2*i:2*i+2],2*i,2*i+1) for i in range(len(a)//2)]


def diagram(p):
    n=len(p)
    P=[[None,None,2*i,2*i+1] for i in range(n)]
    for i,t in enumerate(p):
        P[t][:2]=[2*i,2*((i+1)%n)+1]
    return P


def rank(R):
    B={}
    for r in R:
        f.add(B,r)
    return len(B)


def project(r,S):
    x,y=r
    return x&S,y&S


def raw_form(order):
    # Send one column per freely chosen chord increment, normalized at entry.
    n=len(order)//2
    F=[None]*n
    L=[None]*n
    prefix=(0,0)
    targets={}
    pos=[[] for _ in range(n)]
    for j,(_,i,w) in enumerate(order):
        pos[i].append(j)
        first=F[i] is None
        q=f.plus(prefix,f.L(i,1 if first else -1))
        (F if first else L)[i]=f.plus(prefix,q)
        targets[w]=q[::-1] if j%2 else q
        prefix=q
    assert not any(prefix) and rank(F)==rank(L)==n
    # Signed chord matrix computed separately from the alternating endpoints.
    K=[]
    for x,y in pos:
        k=f.total(*(f.L(c,int(x<u<y<v)-int(u<x<v<y)) for c,(u,v) in enumerate(pos)))
        K.append(k)
    assert all(f.plus(u,k[::-1])==v for k,u,v in zip(K,F,L))
    return F,L,targets,K


def census():
    P=slots(A)
    order=visits(P,22)
    F,L,target,K=raw_form(order)
    _,columns=response(order)
    last=[None]*len(P)
    for u,i,v in order:
        last[i]=f.plus(columns[u],columns[v][::-1])
    for e in (23,20):
        results=Counter()
        for S in range(1,1<<len(P)):
            R=[(L if S>>i&1 else F)[i] for i in range(len(P))]
            real=rank(R+[target[e]])>rank(R)
            pred=[project(K[i],S) for i in bits(S)]
            raw=rank(pred+[project(target[e],S)])>rank(pred)
            changed=rank(pred+[project(columns[e],S)])>rank(pred)
            actual=[project(last[i],S) for i in bits(S)]
            corrected=rank(actual+[project(columns[e],S)])>rank(actual)
            assert real==corrected and len(P)-rank(R)==S.bit_count()-rank(actual)
            if e==23 and S in [1<<11,1<<3,5]:
                assert (raw,real)==((True,False) if S==1<<11 else (False,True))
            results[raw,changed,real]+=1
        table=Counter()
        for (k,l,t),v in results.items():
            table[k,t]+=v
        assert (table[True,True],table[True,False],table[False,True])==(
            (0,2032,998) if e==23 else (1001,2341,1350))
        print("principal",e,sorted(results.items()))


def span(words):
    return rank(f.total(*(f.L(i,t) for i,t in enumerate(w))) for w in words)


def support(P):
    # Independent enumerator on the conserved sum shared by both visits.
    T=visits(P,0)
    V=set()
    for z in product(range(3),repeat=len(P)):
        w=[0]*(2*len(P))
        for u,j,v in T:
            w[v]=(z[j]-w[u])%3
        assert w[0]==0
        if all(w[i]==w[j] or w[k]==w[l] for i,j,k,l in P):
            V.add(tuple(w))
    return V


def samples(P):
    W=set()
    for _,_,_,good,Y in rotations(P,0):
        for j in bits(good):
            for t in [1,2]:
                W.add(tuple(f.value(f.L(j,t),f.plus(Y[i],Y[0][::-1]))
                            for i in range(len(Y))))
    return W


def pressure():
    for p,m in [([2,3,10,5,6,1,8,9,4,11,0,7],(0,6)),
                ([2,9,4,5,0,7,8,3,10,11,6,1],(4,10))]:
        P=diagram(p)
        E=[((i+j)%12,p[i],1) for i in range(12) for j in (0,1)]
        assert simple(P) and not shore(E,12,1) and not shore(E,12,2)
        W=samples(P)
        pairs=[(i,j) for i,j in combinations(range(24),2) if all(w[i]==w[j] for w in W)]
        assert pairs==[(a,a+12) for a in m]
        for i,j in pairs:
            assert two(P,i,j,1)
    for a,key,g in [(SMALL,14,0),(CLOSED,6,16),(B,8,20)]:
        P=slots(a)
        V=support(P)
        W=samples(P)
        assert W<=V
        counts=Counter((w[key]-w[g])%3 for w in V)
        print("truth",len(P),len(V),span(V),len(W),span(W),sorted(counts.items()))
        if a==SMALL:
            assert (len(V),span(V),len(W),span(W))==(33,8,28,7)
            assert all(w[0]!=w[1] or w[0]==w[14] for w in W)
            assert any(w[0]==w[1]==w[12] and (w[14]-w[12])%3==1 for w in V)
        elif a==CLOSED:
            assert counts=={0:121}
        else:
            assert counts=={0:267,1:108,2:108} and len(W)==60 and span(W)==9


def large():
    rng=Random(238)
    for n in (24,48,96,144):
        while True:
            P=diagram(rng.sample(range(n),n))
            if simple(P):
                break
        # Stop once the columns span the quotient by common translation.
        R={}
        seen=0
        for _,_,_,good,Y in rotations(P,0):
            seen+=1
            rows=[f.plus(Y[i],Y[0][::-1]) for i in range(2*n)]
            for j in bits(good):
                f.add(R,f.total(*(f.L(i,f.value(r,f.L(j))) for i,r in enumerate(rows))))
                if len(R)==n:
                    break
            if len(R)==n:
                break
        print("growth",n,seen,len(R))
        assert len(R)==n


def run():
    controls()
    census()
    pressure()
    large()
    markers=[]
    for seed in (37,38):
        for a,j in [(A,208),(A,184),(CLOSED,58),(B,76)]:
            C,K=transformed(printed_rows(len(a)*3,neg(a)),Random(seed))
            log=[]
            W=read(C,K[j],log)
            if a!=A:
                assert W is None
                W=second(C,K[j],log)
            print("trial",len(C),K[j],log)
            if a==CLOSED:
                assert W is False
                continue
            if a==B:
                assert earlier(C,K[j],cap=1)
            assert W and score(C,W)==0
            V=W|{len(W)+1:0,len(W)+2:0}
            assert score(force(C,K[j]),V)==0
            if j==208:
                assert [score(force(C,K[q]),V) for q in (208,211,214)]==[0,1,1]
                D=Selector(V,force(C,K[j]),seed-37)
                i=2*len(V)
                assert D.variables[i:i+2]==bytes((38-seed,seed-37))
                probe(Field(D.Q),D)
                markers.append(D.variables[i+1])
    calls(packet(),markers)


if __name__=="__main__":
    run()
