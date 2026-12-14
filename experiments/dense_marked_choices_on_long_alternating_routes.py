"""Each tuple in an edge list is (first vertex, second vertex, first mark)."""
from itertools import combinations


def rails(L):
    E=[]
    for i,mark in enumerate((1,2,0)):
        last=0
        for j in range(L):
            a=2+4*(L*i+j)
            b,c,d=a+1,a+2,a+3
            E.append((last,a,mark if not j else 0))
            E.extend((u,v,0) for u,v in ((a,c),(a,d),(c,d),(b,c),(b,d)))
            last=b
        E.append((last,1,mark if not L else 0))
    return 2+12*L,E


def expand(n,E,t):
    """One K_{s,s-1} per old vertex where s=3t, one external edge per port."""
    s=3*t
    N=2*s-1
    out=[(v*N+i,v*N+s+j,0) for v in range(n) for i in range(s) for j in range(s-1)]
    used=[0]*n
    for v,w,c in E:
        out.extend((v*N+used[v]+i,w*N+used[w]+i,c) for i in range(t))
        used[v]+=t
        used[w]+=t
    assert used==[s]*n
    return n*N,out


def menus(n,E,s=1):
    M=[[] for _ in range(n)]
    for j,(v,w,c) in enumerate(E):
        for i in range(s):
            M[v].append((4<<(s*j+i))^c)
            M[w].append(4<<(s*j+i))
    return M


def parallel(L,s):
    return menus(*rails(L),s)


def simple(L,t):
    return menus(*expand(*rails(L),t))


def fano(lines):
    T=[(a-1,b-1,(a^b)-1) for a,b in combinations(range(1,8),2) if a^b>b]
    A=[[0,3,0],[0,1,2],[0,1,0],[0,2,0]]+[[0,0,0]]*3
    return [[(4<<P[i])^c for i,c in zip(R,Z)] for P in lines for R,Z in zip(T,A)]


def plane():
    lines=[[7*j+i for i in range(7)] for j in range(7)]
    lines.extend([7*i+(a*i+b)%7 for i in range(7)] for a in range(7) for b in range(7))
    return fano(lines)

def complete_even(n):
    """Two nonzero colours on opposite sides of two different pairings."""
    assert n>=6 and not n%2
    E=[]
    for u,v in combinations(range(n),2):
        mark=1 if (u,v) in [(0,1),(2,3)] else 2 if (u,v) in [(0,2),(1,3)] else 0
        E.append((u,v,mark))
    return menus(n,E)
