"""Public controls. Only the generator sees the graph before row mixing."""
from itertools import combinations

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import encode,mixed


def tetrahedron(y=0):
    return list(combinations((1,2,4,8),3)),y


def cubic(t,odd=False):
    """Two cycles joined by a matching. At t=2 use the complete four-vertex graph."""
    assert t>=2
    M=[[] for _ in range(2*t)]
    if t==2:
        E=list(combinations(range(4),2))
    else:
        E=[(a*t+i,a*t+(i+1)%t) for a in (0,1) for i in range(t)]
        E.extend((i,t+i) for i in range(t))
    for i,(v,w) in enumerate(E):
        M[v].append(1<<i)
        M[w].append(1<<i)
    return M,(1<<len(E))-1 if odd else 0


def rows(M,y):
    """Use the first entry as the zero-state choice of each exclusive block."""
    F=[]
    n=0
    D=[]
    for a,*rest in M:
        y^=a
        X=[]
        for b in rest:
            X.append(1<<n)
            D.append(a^b)
            n+=1
        F.extend({x|v for v in X[i+1:]} for i,x in enumerate(X[:-1]))
    for i in range(max([y]+D).bit_length()):
        f={1<<j for j,d in enumerate(D) if d>>i&1}
        F.append(f|{0} if y>>i&1 else f)
    return n,F


def printed(M,y,sign,seed=37):
    n,F=rows(M,y)
    H=mixed(n,F,seed)
    return n,F,H,encode(n,[f.copy() for f in H],sign,14,with_primary=True)


def hubs(t,yes):
    """Every edge is available at exactly its two ends. Each site must choose."""
    assert t>=3
    M=[[] for _ in range(t+3)]
    for i in range(3):
        for j in range(t):
            label=1<<(t*i+j)
            M[i].append(label)
            M[j+3].append(label)
    return M,(1<<(t-3))-1 if yes else 0
