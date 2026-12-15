"""An alternating cube for each omitted pure clause on a signed cubic cover.

Grant all edge exact-one equations, all edge pair exclusions and the request.
Keep all original signed clauses other than the omitted pure rows. Test the
isolation over Z, so the obstruction also works in characteristic three.
"""
from collections import Counter
from random import Random
import networkx as nx

from ternary_cubic_closure_after_the_signed_choice_totals import (
    core, instance, transformed, printed_rows, RainbowSource, force,
    slope, identify, requested_index, grid, square, local_check)
from testing_a_forced_neighbour_before_the_square_choice import evidence


def local_domain(E,req):
    incident={}
    for i,(u,v,P) in enumerate(E):
        incident.setdefault(u,[]).append((i,0))
        incident.setdefault(v,[]).append((i,1))
        for xy,e in P.items():
            if req==e: pin=(i,xy,u,v)
    seed,f,u,v=pin
    assert len(incident)*3==len(E)*2

    def assign(todo, W, solution):
        if todo:
            i=todo[0]
            a,b,P=E[i]
            for x,y in P:
                if a in W and (a,x) in W[a] or b in W and (b,y) in W[b]:continue
                if a in W:W[a].add((a,x))
                if b in W:W[b].add((b,y))
                solution[i]=(x,y)
                yield from assign(todo[1:],W,solution)
                if a in W:W[a].remove((a,x))
                if b in W:W[b].remove((b,y))
        else:yield dict(solution)

    U={u,v}
    log=[]
    while True:
        seen=Counter({i:0 for i in range(len(E))})
        for w in U: seen.update(i for i,d in incident[w])
        branch={w:set() for w in U}
        branch[u].add((u,f[0]))
        branch[v].add((v,f[1]))
        todo=[i for i in sorted(seen,key=lambda i:-seen[i]) if i!=seed and seen[i]]
        A=[]
        for S in assign(todo,branch,{seed:f}):
            A.append(S)
            assert len(A)<=3000
        dom={i:{S[i] for S in A} for i in todo}
        ext={w for w in incident if w not in U and (
              sum(seen[i] for i,d in incident[w])>=2 or any(
                seen[i] and len(dom[i])<3 for i,d in incident[w]))}
        log.append((len(U),len(A),len(ext)))
        assert A and len(U)<=13
        if not ext:
            return U,A,incident,seen,log
        U|=ext

def opposite_cubes(C,key,M,req):
    """This time grant even the pure pair exclusions. For each unpinned
    edge, find a perfect matching avoiding its entire three-name fibre."""
    T = M.triples
    l,r,pin = T[req]
    H = nx.Graph()
    for i,(x,y,z) in enumerate(T):
        if x!=l and y!=r and z!=pin:
            H.add_edge(x,~y,fibre=z,idx=i)
    n = len(T)//3
    X = set(range(n))-{l}
    D = force(C,key)
    owner,rare = {},set()
    for i,((b,m),group) in enumerate(zip(M.local,M.source.cores)):
        for v in group.sites:
            owner[v] = T[i][2]
        rare.add(group.sites[b.bit_length()-1])
    omitted = {}
    for j,R in enumerate(D):
        if all(abs(v) in owner and abs(v) not in rare for v in R):
            z, = {owner[abs(v)] for v in R}
            if z!=pin:
                omitted.setdefault(z,[]).append(j)
    assert len(omitted)==n-1 and all(len(j)==4 for j in omitted.values())
    deleted = set().union(*omitted.values())
    alternate = [sum((-1)**i.bit_count() for i in range(8) if x>>i&1)
                 for x in range(256)]
    for z in omitted:
        F = H.copy()
        F.remove_edges_from((x,y) for x,y,data in H.edges(data=True) if data["fibre"]==z)
        B = nx.bipartite.maximum_matching(F,top_nodes=X)
        assert len(B)==2*len(X)
        selected = {F[x][B[x]]["idx"] for x in X}|{req}
        assert all(len({T[i][u] for i in selected})==n for u in (0,1))
        assert {i for i in selected if T[i][2] in (pin,z)}=={req}
        W = M.old_word(selected,pay=False)
        W.update({len(W)+1:0,len(W)+2:1})
        for j in omitted[z]:
            V = {v:255*a for v,a in W.items()}
            V.update(zip(map(abs,D[j]),(170,204,240)))
            for t,R in enumerate(D):
                bad = 255
                for x in R:
                    bad &= V[abs(x)]^(255 if x>0 else 0)
                assert t in deleted or bad==0
                assert abs(alternate[bad])==(t==j)
    return len(deleted)


def check_cubes(C,key,M,E,U,A,incident,seen):
    masks = [0xaa,0xcc,0xf0]
    names = [c.sites[r.bit_length()-1]*(-1 if r&m else 1)
             for c,(r,m) in zip(M.source.cores,M.local)]
    D = force(C,key)
    ids = {tuple(sorted(row)):j for j,row in enumerate(D)}
    omitted = {}
    for v in incident.keys()-U:
        for c in range(3):
            raw = tuple(sorted(names[i] for e,d in incident[v]
                               for xy,i in E[e][2].items() if xy[d]==c))
            assert len(raw)==3 and raw in ids
            omitted[ids[raw]] = v,c
    assert len(omitted)==3*(len(incident)-len(U))

    def colour(e,d,c):
        xy, = [xy for xy in E[e][2] if xy[d]==c]
        return xy

    def values(j):
        v,c = omitted[j]
        first,second,third = sorted(incident[v],key=lambda a:seen[a[0]])
        assert seen[first[0]]==seen[second[0]]==0
        g,s = third
        alternatives = [{e:next(iter(P)) for e,(_,_,P) in enumerate(E)} for _ in range(2)]
        for i,V in enumerate(alternatives):
            if seen[g]:
                W = next(S for S in A if (S[g][s]==c)==(i==0))
            else:
                W = A[0]
                V[g] = colour(g,s,(c+i)%3)
            V.update(W)
        # The two free edges change on separate coordinates. Other entries
        # are constant or depend only on the third coordinate.
        switches = {e:(masks[i],colour(e,d,c),colour(e,d,(c+i+1)%3))
                    for i,(e,d) in enumerate([first,second])}
        active = [0]*len(names)
        for e,(_,_,P) in enumerate(E):
            r,a,b = switches.get(e,(masks[2],alternatives[0][e],alternatives[1][e]))
            active[P[a]] |= r
            active[P[b]] |= r^255
            assert sum(active[i] for i in P.values())==255
        word = {}
        for value,(bit,flip),record in zip(active,M.local,M.source.cores):
            for k,name in enumerate(record.sites):
                word[name] = value ^ (0 if bit>>k&1 else 255) ^ (255 if flip>>k&1 else 0)
        word[len(word)+1] = 0
        word[len(word)+1] = 255
        assert all(x in (0,255,170,85,204,51,240,15) for x in word.values())
        return word

    alternate = [sum((-1)**j.bit_count() for j in range(8) if x>>j&1)
                 for x in range(256)]
    for j in omitted:
        P = values(j)
        for i,R in enumerate(D):
            failed = 255
            for v in R:
                failed &= P[abs(v)]^(255 if v>0 else 0)
            assert (i in omitted or not failed)
            assert alternate[failed]==(i==j)
    return len(omitted)


def compare(T,seed,index,decline,cubes):
    C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
    key = K[3*index+1]
    M = RainbowSource(C)
    req = requested_index(M,key)
    sides,E = identify(M.triples)
    U,A,incident,seen,log = local_domain(E,req)
    assert all(len(S)==sum(int(t>0) for t in seen.values()) for S in A)
    for S in A:
        assert all({S[i][d] for i,d in incident[v]}=={0,1,2} for v in U)
        assert req in {E[i][2][xy] for i,xy in S.items()}
    cnt = None
    if cubes:
        cnt = check_cubes(C,key,M,E,U,A,incident,seen),opposite_cubes(C,key,M,req)
    if decline:
        assert slope(sides,E,req) is not False and local_check(M,key) is None
    else:
        assert local_check(M,key) is False
    print('pin, file, retained, omitted checks',key,len(C),log,cnt,flush=True)


if __name__=='__main__':
    assert __debug__
    evidence()
    for seed in (37,38):
        compare(core(),seed,1,True,True)
        compare(instance(),seed,1,True,True)
        for w in (3,4,5,16):
            T = grid(w)
            c = -w*w%3
            # The reflected edge and its immediate neighbour.
            compare(T,seed,3+(c+1)%3,False,w<=4)
            compare(T,seed,12+c,False,w<=4)
            C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
            assert square(C,K[10+3*c],circuit=False)
