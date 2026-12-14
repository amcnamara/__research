"""Same acquired quotient for the one-bit, two-bit and randomized backends."""
from functools import partial,reduce
from itertools import combinations,product
from operator import xor
from random import Random

from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,lift,packet,probe,score,undo)
from checking_two_unmarked_directions_on_long_choice_paths import (
    differences,paired,separate)
from nonrooted_choices_on_faces_and_cubic_graphs import printed
from retaining_both_marks_on_projected_choice_menus import known
from separating_a_hidden_plane_by_the_rank_between_choice_columns import (
    acquire,choices,projections,values)
from transferring_single_bit_answers_between_matching_components import (
    bounded,compress,reduce_graph,sample,single_bit)


def dup(k):
    M=paired(k)
    M[0]=[0,1,2,4,8,13]
    return M


def stars(k,copies=1):
    M=separate(k)
    for j in range(copies):
        V=[[] for _ in range(4)]
        for i,(a,b) in enumerate(combinations(range(4),2)):
            e=4<<(2*k+6*j+i)
            V[a].append(e^([0,1,2][i] if a==0 else 0))
            V[b].append(e)
        M+=V
    return M


def direct():
    A=[{0,4,8,13},{0,16,32,50},{0,64,128,195}]
    for T,want in zip((A,A+A,A+[{0,1,2}],A+[{0,4,8,1,2,5}]),(64,235,192,192)):
        hits={reduce(xor,z,0) for z in product(*T)}
        assert len(hits)==want
        for y in range(256):
            st,z,log=known(T,y,1,2)
            assert st==("verified" if y in hits else "empty")
        print("all buckets",len(T),len(hits))
    log=known(A+[{0,1,2}],1,1,2,backend=single_bit)[2]
    assert [x[0] for x in log]==["force","match"]*2
    assert log[1][-2] not in log[1][-1] and log[3][-2] in log[3][-1]
    print("second pair",log)
    for k in (6,12):
        for source,targets in ((paired,[3,1]),(separate,[5,7,20,21,22,23])):
            for y in targets:
                M=list(map(set,source(k)))
                log=[]
                s,out,a=known(M,y,1,2,backend=partial(single_bit,trace=log))
                v,z,b=known(M,y,1,2,backend=partial(sample,rng=Random(37)))
                no=y in (1,7)
                assert (s,v)==(("empty","outside") if no else ("verified","verified"))
                assert log==([(2,2,0,[1,1])] if y>=20 else [(1,1,0,[1])])
    for y in range(4):
        s,out,L=known(list(map(set,stars(6,2))),y,1,2,backend=single_bit)
        assert s=="verified" and len(L[-1][-1])==4
    print("two varying planes",L)
    # A uniform assignment to all indeterminates can cancel real solutions.
    E=[(0,1,0),(1,2,0),(2,3,0),(0,3,0)]
    # The two nonzero terms have opposite signs after reversing one pair.
    E[-1]=(3,0,0)
    assert set(bounded(4,E))=={0} and not sample(4,E,weights=[1]*4)
    rng=Random(13)
    exact=losses=0
    for n in range(2,16,2):
        for j in range(70):
            E=[(u,v,rng.randrange(4)) for u,v in combinations(range(n),2)
               if rng.random()<.52]
            S=bounded(n,E)
            M=single_bit(n,E)
            if M is not None:
                assert set(M)==set(S)
                exact+=1
            P=sample(n,E,rng=rng)
            assert P.keys()<=S.keys()
            for col,indices in P.items():
                assert reduce(xor,(E[j][2] for j in indices),0)==col
                assert sorted(v for j in indices for v in E[j][:2])==list(range(n))
            losses+=int(P.keys()!=S.keys())
    print("matching graphs",490,exact,losses,flush=True)


def wider():
    rng=Random(37)
    for h in (3,7,19,40):
        n=2*h
        E=[(2*i,2*i+1,c) for i in range(h) for c in (0,1<<i,1<<((i+1)%h))]
        word,sh,picked,out,dim,paths=reduce_graph(n,E,h)
        assert dim==len(picked)==h and not out
        assert all(word(rng.getrandbits(h)) is not None for _ in range(100))
        print("full",h,dim,len(picked),len(out))
    for h in (3,7,19,40):
        # The last component can supply either high bit but not both.
        E=[(2*i,2*i+1,c) for i in range(h-2) for c in (0,1<<i)]
        last=len(E)
        E+=[(2*h-4,2*h-3,c) for c in (0,1<<(h-2),1<<(h-1))]
        E+=[(2*h-2,2*h-1,c) for c in (0,1)]
        # Other low bits carried by a single component also enter the
        # reached set through a final redundant block touching every low bit.
        E+=[(2*h,2*h+1,(1<<(h-2))-1),(2*h,2*h+1,0)]
        word,shift,picked,out,dim,paths=reduce_graph(2*h+2,E,h)
        assert dim==h and len(picked)==h-2 and out==[h-2]
        for upper in range(4):
            target=(upper<<(h-2))^rng.getrandbits(h-2)
            hits=[word(target,{out[0]:(last+j,)}) for j in range(3)]
            assert sum(x is not None for x in hits)==int(upper!=3)
        print("remaining",h,dim,len(picked),len(out))
    I,J,paths,group=compress([{1:0,2:0},{1:0}])
    assert paths==[1,3] and len(group)==2
    print("exchange",paths)


def signed():
    forced=[]
    for factory,targets in ((paired,(3,1)),(separate,(23,7)),(dup,(1,)),(stars,(0,1,2,3))):
        for y,s in product(targets,range(2)):
            n,F,H,(C,mark,P)=printed(factory(6),y,s)
            m,G,expand,_,free=acquire(C)
            assert m==n and not free
            T,want,back=choices(m,G)
            M=list(map(set,T))
            U,_,cut=next(projections(differences(M),limit=96))
            trace=[]
            no=(factory is paired and y==1 or factory is separate and y==7
                or factory is stars and y==3)
            backends=[bounded,partial(single_bit,trace=trace),partial(sample,rng=Random(37))]
            statuses=[]
            for i,be in enumerate(backends):
                st,x,L=known(M,want,*U,backend=be)
                statuses.append(st)
                if i==1 and factory is stars or i==2 and no:
                    assert st=="outside"
                    continue
                assert st==("empty" if no else "verified")
                if st=="verified":
                    word=back(sum(B[v] for B,v in zip(T,x)))
                    assert not values(G,word)
                    W=expand(word)
                    u=lift(P,W)
                    assert not score(C,W) and not values(H,u) and not values(F,undo(n,u))
                    if factory is dup and i==1:
                        assert L[0][0]=="force"
                        sel=Selector(W,C,s)
                        assert sel.variables[2*len(W)+1]==s
                        probe(Field(sel.Q),sel)
                        forced.append(s)
            if factory is stars:
                assert trace[0][:3]==(2,0,1)
            print("signed",factory.__name__,y,s,n,len(C),U,cut,trace,statuses,flush=True)
    assert forced==[0,1]
    return forced


if __name__=="__main__":
    controls()
    direct()
    wider()
    calls(packet(),signed())
