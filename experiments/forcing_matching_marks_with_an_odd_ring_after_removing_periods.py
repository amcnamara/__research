"""Complete a marked graph using a single cycle with odd edge demands.

Input precondition: nonempty loopless graph, minimum degree two (remove forced
leaves and isolated vertices first). Every incidence of an output vertex is
a possible menu entry. The last step uses no choice of period.
"""
from itertools import combinations
from functools import reduce
from operator import xor


def four():
    return 4,[(a,b,b-1 if a==0 else 0) for a,b in combinations(range(4),2)]


def build(n,E,target=0,ring=True):
    ports=[[] for _ in range(n)]
    for j,(u,v,c) in enumerate(E):
        assert u!=v and c in range(4)
        ports[u].append(j)
        ports[v].append(j)
    edges=[]
    root={}
    count=n
    for v,L in enumerate(ports):
        assert len(L)>=2
        if len(L)<=3:
            for j in L:
                root[v,j]=v
            continue
        path=[v]+list(range(count,count+2*len(L)-2))
        count+=len(path)-1
        edges.extend((x,y,0) for x,y in zip(path,path[1:]))
        for j,x in zip(L,path[::2]):
            root[v,j]=x
    first=[]
    groups=[]
    for j,(u,v,c) in enumerate(E):
        first.append(len(edges))
        path=[root[u,j]]
        for _ in range(1+int(j==0)*max(0,6-len(E))):
            path.extend([count,count+1])
            groups.append((count,count+1))
            count+=2
        path.append(root[v,j])
        for k,(a,b) in enumerate(zip(path,path[1:])):
            edges.append((a,b,c if k==0 else 0))
    deg=[0]*count
    for x,y,c in edges:
        deg[x]+=1
        deg[y]+=1
    assert set(deg)<={2,3}
    D=[x for pair in groups for x in pair]
    D+=sorted({i for i,k in enumerate(deg) if k==2}-set(D))
    if ring:
        for j,x in enumerate(D):
            c=1 if j in (0,2,4) else 2 if j in (6,8,10) else 0
            edges.append((x,count+j,c))
        for j in range(len(D)):
            target^=4<<len(edges)
            edges.append((count+j,count+(j+1)%len(D),0))
        count+=len(D)
    M=[[] for _ in range(count)]
    for j,(u,v,c) in enumerate(edges):
        M[u].append((4<<j)^c)
        M[v].append(4<<j)
    def decode(x):
        assert len(x)==count and all(a in T for a,T in zip(x,M))
        assert reduce(xor,x,0)==target
        selected={a>>2 for a in x}
        I=[j for j,k in enumerate(first) if 1<<k in selected]
        assert sorted(v for j in I for v in E[j][:2])==list(range(n))
        assert reduce(xor,(E[j][2] for j in I),0)==target&3
        return I
    return M,target,edges,decode


def example(target=0):
    return build(*four(),target)[:2]
