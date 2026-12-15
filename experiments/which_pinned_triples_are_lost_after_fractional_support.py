"""Exact positive primal and separating dual checks for pinned triples."""
from random import Random
import z3
from forcing_every_surviving_triple_in_the_twisted_colouring import triples
from positive_triple_probes_on_signed_cyclic_sat_matchings import positive_probe_matching


def planted(q,seed):
    rng = Random(seed)
    L = [list(range(q))*2 for _ in range(3)]
    for row in L:
        rng.shuffle(row)
    T = list(zip(*L))+[(i,i,i) for i in range(q)]
    rng.shuffle(T)
    return T


def switched(q,seed,p):
    H = planted(q,seed)
    a,b,c = H[p]
    H[p] = a,b,q
    H += [(q+i,q+(i+j)%3,q+(i+2*j)%3) for i in range(3) for j in range(3)]
    H[3*q] = q,q,c
    return H


def scopes(T):
    q = len(T)//3
    R = [[i for i,t in enumerate(T) if t[h]==a] for h in range(3) for a in range(q)]
    assert all(len(A)==3 for A in R)
    return R


def restrict(R,S,pin):
    return S-{v for A in R if pin in A for v in A if v!=pin}


def weights(R,S,*,signed=False):
    n = len(R)
    X = [z3.Int(f'z{i}') if signed else z3.Real(f'x{i}') for i in range(n)]
    s = z3.SolverFor('QF_LIA' if signed else 'QF_LRA')
    s.add([sum(X[i] for i in A)==1 for A in R])
    s.add([X[i]==0 for i in range(n) if i not in S])
    if not signed:
        s.add([X[i]>0 for i in S])
    if s.check()!=z3.sat:
        return
    m = s.model()
    w = [m[x].as_long() if signed else m[x].as_fraction() for x in X]
    assert all(sum(w[i] for i in A)==1 for A in R)
    assert all(not x if i not in S else signed or x>0 for i,x in enumerate(w))
    return w


def separate(R,S,zero):
    # On allowed columns a nonnegative linear combination certificate:
    # sum of RHS -1 refutes feasibility, or 0 forces every column in zero off.
    n = len(R)
    Y = [z3.Real(f'y{i}') for i in range(n)]
    s = z3.SolverFor('QF_LRA')
    rhs = 0 if zero else -1
    s.add(sum(Y)==rhs)
    col = [[i for i,A in enumerate(R) if j in A] for j in range(n)]
    s.add([sum(Y[i] for i in col[j])>=int(j in zero) for j in S])
    assert s.check()==z3.sat
    m = s.model()
    w = [m[x].as_fraction() for x in Y]
    assert sum(w)==rhs
    assert all(sum(w[i] for i in col[j])>=int(j in zero) for j in S)
    return w


def pruning(T,pin=None):
    R = scopes(T)
    n = len(T)
    S = set(range(n))
    if pin is not None:
        S = restrict(R,S,pin)
    X = [z3.Real(f'x{i}') for i in range(n)]
    s = z3.SolverFor('QF_LRA')
    s.add([x>=0 for x in X]+[sum(X[i] for i in A)==1 for A in R])
    if pin is not None:
        s.add(X[pin]==1)
    rounds = []
    while S:
        keep = set()
        for i in sorted(S):
            if s.check(X[i]==1)==z3.sat:
                m=s.model()
                w=[m[x].as_fraction() for x in X]
                assert w[i]==1 and all(x>=0 if j in S else x==0 for j,x in enumerate(w))
                assert all(sum(w[j] for j in A)==1 for A in R)
                keep.add(i)
            else:
                separate(R,restrict(R,S,i),set())
        rounds.append(len(keep))
        if keep==S:
            break
        s.add([X[i]==0 for i in S-keep])
        S=keep
    return rounds,S


def strict(T,pins,zero,obstruction):
    n=len(T)
    R=scopes(T)
    S=set(range(n))
    for i in pins:
        assert i in S
        S=restrict(R,S,i)
    assert zero<=S and weights(R,S,signed=True)
    live=S-zero
    assert weights(R,live)
    separate(R,S,zero)
    assert len(obstruction)%2 and all(sum(i in R[r] for r in obstruction)%2==0 for i in live)
    print('strict',n//3,pins,len(S),len(live),obstruction,positive_probe_matching(n//3,T).status)


if __name__=="__main__":
    T=planted(12,289)
    assert not pruning(T,0)[1] and len(pruning(T,20)[1])==12
    T=planted(16,134)
    R=scopes(T)
    S=restrict(R,set(range(48)),7)
    assert len(S-{7})==42 and set(range(48))-S=={9,10,28,42,47}
    assert weights(R,S) and weights(R,S,signed=True)
    I={3,4,6,10,15,16,18,24,27,28,32,33,35,36,42,45}
    assert all(len(I.intersection(A))==1 for A in R)
    for pin,counts in [(None,[18,16,16]),(7,[2,0]),(42,[16,16]),(47,[0])]:
        rounds,live=pruning(T,pin)
        assert rounds==counts and live==(I if counts[-1] else set())
        print('pruning',pin,counts)
    A=switched(3,100,1)
    strict(A,[10],{1,2,5},[0,7,12])
    A=switched(5,76,3)
    strict(A,[16],{3,4,5,6,7},[1,3,9,11,17])
    assert all(len({3,4,5,6,7,15,18,21}.intersection(B))==1 for B in scopes(A))
    strict(triples(),[1,30],{4,5,13,15,16,33,45,47,59,77,87,101,106,117},[0,31,46,57,98])
