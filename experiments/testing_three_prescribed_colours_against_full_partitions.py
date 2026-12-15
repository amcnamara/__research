"""Exact certificates of the distinct-colour trial. Tiny enumeration is audit only."""
from itertools import combinations,product
from collections import Counter
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,packet,probe,score)
from lifting_the_three_colour_trials_to_every_signed_row import force
from prescribing_three_edges_by_crossing_one_signed_request import cross,read,printed_rows,transformed,Random
from three_fixed_colours_on_a_bipartite_cubic_graph import rainbow
from reading_a_chain_of_unmarked_squares_before_the_three_colours import paired,checked
from a_false_colour_with_nonnegative_symmetric_pairs import cuts,graphs


E6,J6 = [(0, 6), (0, 11), (0, 7), (1, 7), (1, 6), (1, 10), (2, 8), (2, 9), (2, 11), (3, 9), (3, 10), (3, 8), (4, 10), (4, 7), (4, 9), (5, 11), (5, 8), (5, 6)],(7,17,5)
E8,J8 = [(0, 8), (0, 13), (0, 10), (1, 9), (1, 10), (1, 15), (2, 10), (2, 12), (2, 14), (3, 11), (3, 14), (3, 8), (4, 12), (4, 9), (4, 13), (5, 13), (5, 15), (5, 11), (6, 14), (6, 11), (6, 9), (7, 15), (7, 8), (7, 12)],(1,9,21)
E10,J10 = [(0,10),(0,11),(0,18),(1,11),(1,19),(1,13),(2,12),(2,10),(2,19),(3,13),(3,12),(3,15),(4,14),(4,13),(4,17),(5,15),(5,16),(5,11),(6,16),(6,14),(6,12),(7,17),(7,15),(7,10),(8,18),(8,17),(8,16),(9,19),(9,18),(9,14)],(2,11,27)
E11,J11 = [(0,11),(0,20),(0,15),(1,12),(1,18),(1,13),(2,13),(2,16),(2,11),(3,14),(3,13),(3,20),(4,15),(4,12),(4,14),(5,16),(5,17),(5,21),(6,17),(6,14),(6,19),(7,18),(7,11),(7,17),(8,19),(8,21),(8,16),(9,20),(9,19),(9,12),(10,21),(10,15),(10,18)],(2,5,20)

def chain(E,pair,k):
 B=list(E)
 for _ in range(k):
  n=max(max(t) for t in B)+1
  p,q=pair
  (a,x),(b,y)=B[p],B[q]
  B[p],B[q]=(a,n+2),(b,n+3)
  pair=(len(B),len(B)+1)
  B.extend([(n,x),(n+1,y),(n,n+2),(n,n+3),(n+1,n+2),(n+1,n+3)])
 return B


def partitions(E):
    left = sorted(set(u for u,v in E))
    rows = [[i for i,(x,y) in enumerate(E) if x==u] for u in left]
    assert all(len(J)==3 for J in rows)
    M = [sum(1<<i for i in J) for J in product(*rows) if len({E[i][1] for i in J})==len(left)]
    F = (1<<len(E))-1
    P = [(a,b,F^a^b) for a,b in combinations(M,2) if not a&b and max(a,b)<(F^a^b)]
    return M,P


def valid(E,J,W):
    assert len(W)==len(E) and [W[i] for i in J]==[0,1,2]
    assert all({W[i] for i,e in enumerate(E) if u in e}=={0,1,2} for e in E for u in e)


def negative(E,J,weights):
    M,P = partitions(E)
    required = sum(1<<i for i in J)
    S = [[x for x in M if x&required==1<<e] for e in J]
    assert all(S)
    assert all(any((x&required).bit_count()!=1 for x in R) for R in P)
    if weights:
        d = len(weights[0])
        chosen = [B[k] for B,W in zip(S,weights) for k in W]
        assert all(sum((x>>e)&1 for x in chosen)==d for e in range(len(E)))
    L=[]
    assert rainbow(E,J,L) is False
    if weights:
        assert rainbow(E,J,rounds=0) is None
    if E in [E10,E11]:
        final = []
        for k,A in enumerate(S):
            gone = sum(1<<e for row in L if row[:2]==("delete",k) for e in row[3])
            final.append([a for a in A if a&gone==0])
        assert list(map(len,final))==[4,4,4]
    print("joint",len(E),len(M),len(P),list(map(len,S)),L[-1])


def circles():
    C=Counter()
    for n in range(3,11):
        E=[(i,n+(i+t)%n) for i in range(n) for t in range(3)]
        M,P=partitions(E)
        for ids in combinations(range(len(E)),3):
            r=sum(1<<x for x in ids)
            hit=any(all((x&r).bit_count()==1 for x in R) for R in P)
            W=rainbow(E,ids)
            assert W is not None and bool(W)==hit
            if hit:
                valid(E,ids,W)
            C[hit]+=1
    print("all circulants",sorted(C.items()))


def family():
    # A single fixed colour at both chosen ports permits two alternating
    # realizations in every inserted square.
    W=[2,1,0,1,0,2,1,0,2,2,1,0,0,2,1,0,2,1]
    valid(E6,J6,W)
    assert W[0]==W[8]
    for k in (1,4,8):
        A=chain(E6,(0,8),k)
        Z=paired(A,J6,[])
        valid(A,J6,Z)
        B=chain(E11,(0,17),k)
        assert rainbow(B,J11) is None
        path=[]
        assert paired(B,J11,path) is False
        assert path[0][1]==k
        print("chain",k,len(A),len(B),path[:2])


def two_chains():
    import networkx as nx
    U=((0,17),(4,29))
    F=chain(chain(E11,U[0],1),U[1],1)
    assert cuts(nx.Graph(F))==(30,30,0)
    assert checked(F,J11,[]) is None
    stats=[]
    for flags in product(range(2),repeat=2):
        E=E11.copy()
        for (i,j),flag in zip(U,flags):
            if flag:
                E[i],E[j]=(E[i][0],E[j][1]),(E[j][0],E[i][1])
        M,P=partitions(E)
        r=sum(1<<i for i in J11)
        assert not any(all((x&r).bit_count()==1 for x in R) for R in P)
        stats.append((len(M),len(P)))
    print("one chain insufficient",stats)


def signed(E,J,need):
    T=cross(E,J)
    if E!=E6:
        for g in graphs(T):
            assert cuts(g)==(len(g),len(g),0)
    out=[]
    for s in (37,38):
        C,K=transformed(printed_rows(len(E),T),Random(s))
        t=K[9*J[1]+4]
        assert read(C,t) is None
        log=[]
        W=read(C,t,backend=lambda G,I:rainbow(G,I,log,rounds=0) if need=="unavoidable" else checked(G,I,log))
        assert W is not None and bool(W)==(E==E6)
        assert log[-1][0]==need,(len(E),s,log)
        if W:
            assert not score(C,W)
            X=W|{len(W)+1:0,len(W)+2:0}
            assert not score(force(C,t),X) and score(force(C,-t),X)==1
            D=Selector(X,force(C,t),s-37)
            i=2*len(X)
            assert D.variables[i:i+2]==bytes((38-s,s-37))
            probe(Field(D.Q),D)
            out.append(D.variables[i+1])
        print("signed",len(C),s,t,need)
    return out


if __name__=="__main__":
    E5=[(i,5+(i+t)%5) for i in range(5) for t in range(3)]
    J5=(0,4,10)
    negative(E5,J5,None)
    negative(E8,J8,[(0,2,4),(0,4,5),(2,2,4)])
    negative(E10,J10,[(0,3),(2,6),(0,3)])
    negative(E11,J11,[(1,8),(3,6),(2,9)])
    circles()
    family()
    two_chains()
    controls()
    assert rainbow([(0,1)]*3,(2,0,1))==[1,2,0]
    signed(E5,J5,"unavoidable")
    signed(E8,J8,"empty")
    signed(E10,J10,"binary-conflict")
    signed(E11,J11,"missing-edge")
    for n in (1,4,8):
        signed(chain(E11,(0,17),n),J11,"square")
    out=signed(E6,J6,"probe")
    calls(packet(),out)
