"""Independently recover the response cut rank from the signed macro graph."""
from itertools import product
from random import Random

from checking_the_signed_ternary_square_witness import (
    printed_rows, transformed, force, score, Selector, probe, Field,
    calls, controls, packet)
from separating_two_arcs_by_a_centred_ternary_change import neg, HIT, MISS
from a_prescribed_colour_requiring_many_changes_of_square_line import hard
from forcing_both_lines_and_branching_on_one_ternary_arc import ring
from lifting_a_signed_reading_over_a_cactus_of_square_pieces import ring as combo
from choosing_a_prescribed_ternary_arc_by_two_cut_images import (
    Chart, f, bits, read, response, frames, partitions)
from looking_for_a_visible_kernel_in_one_ternary_basis import read as changes

orig=[15,24,4,11,6,19,8,3,10,31,12,1,14,17,16,23,18,9,20,27,0,25,2,7,26,29,28,21,30,33,32,5,22,13]
longer=[15,24,52,34,39,47,8,3,10,31,12,1,14,17,16,23,18,9,20,27,0,25,2,7,26,29,28,21,30,43,35,5,49,13,11,41,51,32,45,6,38,37,40,33,53,36,44,19,46,22,48,4,50,42]


def components(E,S):
    # The graph can have parallel edges. Odd sign-cycles kill a component.
    adj={i:[] for i in bits(S)}
    for i,j,a in E:
        if i in adj and j in adj:
            adj[i].append((j,a))
            adj[j].append((i,a))
    label,sign={},{}
    total=0
    for i in adj:
        if i in sign:
            continue
        path=[i]
        sign[i]=1
        live=True
        for v in path:
            for u,a in adj[v]:
                demand=sign[v]*a%3
                if u not in sign:
                    sign[u]=demand
                    path.append(u)
                elif demand!=sign[u]:
                    live=False
        if live:
            label.update({v:total for v in path})
            total+=1
    return total,label,sign


def formula(E,S):
    V=(1<<(len(E)//2))-1
    e=components(E,V)[0]
    s,X,P=components(E,S)
    u,Y,Q=components(E,V^S)
    H=[(0,0)]*u
    b=0
    for i,j,a in E:
        if (S>>i^S>>j)&1:
            b+=1
            if not (S>>i)&1:
                i,j,a=j,i,-a
            if i in X and j in Y:
                k=Y[j]
                H[k]=f.plus(H[k],f.L(X[i],P[i]*a*Q[j]))
    B={}
    for r in H:
        f.add(B,r)
    return b,b+2*(len(B)+e-s-u)


def direct(E):
    # Columns are the outgoing wire variables in source frames.
    pairs=[[[],[]] for _ in range(len(E)//2)]
    for j,(u,v,a) in enumerate(E):
        pairs[u][1].append(f.L(j))
        pairs[v][0].append(f.L(j,a))
    B={}
    for (x,y),(z,t) in pairs:
        f.add(B,f.total(x,y,z[::-1],t[::-1]))
    def r(S):
        D=B.copy()
        for i in bits(S):
            for a,b in pairs[i]:
                f.add(D,f.plus(a,b[::-1]))
        return len(D)-len(B)
    n=len(pairs)
    V=(1<<n)-1
    assert r(V)==n
    return lambda S:r(S)+r(V^S)-n


def random_checks():
    rng=Random(264)
    tests=0
    balanced=0
    for n in range(2,11):
        for k in range(20):
            v=list(range(n))
            rng.shuffle(v)
            local=[rng.choice((1,2)) for _ in v]
            E=[(i,j,local[i]*local[j]%3 if k%3==0 else rng.choice((1,2)))
               for i in v for j in ((i+1)%n,v[i])]
            exact=direct(E)
            balanced+=components(E,(1<<n)-1)[0]
            for S in range(1<<(n-1)):
                b,w=formula(E,S)
                assert w==exact(S) and 0<=w<=b
                tests+=1
    for n in (2,4,8,20,80):
        E=[(i,(i+1)%n,a) for i in range(n) for a in (1,2)]
        S=sum(1<<i for i in range(0,n,2))
        assert formula(E,S)==(n*2,0) and not direct(E)(S)
    # Two cells linked by (u,v)->(u,-v+t), t=0 then 1.
    # Keep all four joint solutions, not just one per zero response.
    count=[0]*3
    for x,y in product(range(3),repeat=2):
        if x*(x+1)%3==0 and y*(y-1)%3==0:
            count[(x+y+1)*2%3]+=1
    assert count==[1,1,2]
    print("signed tests",tests,"balanced",balanced,"pin",count)


def independent_chart(C,key):
    M=f.RainbowSource(C)
    rare={s.sites[b.bit_length()-1]*(-1 if m&b else 1):i
          for i,(s,(b,m)) in enumerate(zip(M.source.cores,M.local))}
    sides,E=f.identify(M.triples,parallel=True)
    for P in partitions(sides,E):
        count,D=frames(E,P)
        if count:
            return Chart(E,D,rare[key])
    raise ValueError("missing partition")


def on_chart(C,key):
    Z=independent_chart(C,key)
    E=Z.links()
    exact=direct(E)
    # Exchange the whole basis to its complement. No matrix counts as data.
    A,*_=response(Z.C,Z.L,[i^1 for i in Z.I],Z.pin)
    def off(S):
        B={}
        for i in bits(S):
            x,y=A[i]
            f.add(B,(x&~S,y&~S))
        return len(B)
    rng=Random(9)
    cases=range(1,Z.full//2+1) if Z.n<=10 else [rng.randrange(1,Z.full) for _ in range(60)]
    for S in cases:
        g,w=formula(E,S)
        assert g==Z.physical(S)
        assert w==exact(S)==Z.width(S)==off(S)*2==off(S^Z.full)*2
        assert w==len(Z.space(S))+len(Z.space(Z.full^S))-Z.n
        if len(C) in (720,900,1530,2430):
            assert g<=8*w
    # Count actual solutions, including intersections of the two planes once.
    if Z.n<=10:
        tally=[0,0,0]
        for p in product(range(3),repeat=Z.n):
            x=f.total(*(f.L(i,y) for i,y in enumerate(p)))
            if all(not y or (f.value(Z.A[i],x)+f.value(Z.b,f.L(i)))%3==0
                   for i,y in enumerate(p)):
                tally[f.value(Z.p,x)]+=1
        return tuple(tally)


def one(T,j,seed,wanted,counts=None):
    C,K=transformed(printed_rows(len(T)//3,T),Random(seed))
    log=[]
    W=read(C,K[j],log,cap=8)
    assert W if wanted else W is False
    if W:
        assert score(C,W)==0 and score(force(C,K[j]),W|{len(W)+1:0,len(W)+2:0})==0
    n,w,g,peak,lost,tally,d=log[0]
    expected=on_chart(C,K[j])
    assert expected is None or tally==expected
    if counts:
        assert sorted(tally)==sorted(counts)
    if len(C) in (720,1980,3960):
        assert changes(C,K[j],cap=3) is None
    print("reading",len(C),K[j],log,flush=True)
    return C,K,W


def run():
    random_checks()
    controls()
    markers=[]
    for seed in (37,38):
        C,K,W=one(neg(HIT),22,seed,True,(107,10,10))
        V=W|{len(W)+1:0,len(W)+2:0}
        assert [score(force(C,K[j]),V) for j in (19,22,25)]==[1,0,1]
        D=Selector(V,force(C,K[22]),seed-37)
        i=2*len(V)
        assert D.variables[i:i+2]==bytes((38-seed,seed-37))
        probe(Field(D.Q),D)
        markers.append(D.variables[i+1])
        one(neg(MISS),100,seed,False,(47,0,0))
        one(neg(orig),220,seed,True,(2247,468,468))
        one(neg(longer),220,seed,True,(448579,92474,92474))
        one(hard(2),118,seed,True,(180019,584,584))
        one(hard(4),118,seed,True,(1977450175,5104,5104))
        one(ring(4),4,seed,True)
        one(combo(1),4,seed,False)
    calls(packet(),markers)


if __name__=="__main__":
    run()
