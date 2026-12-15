"""Keep every edge identity at repeated minimum cuts of a cubic 3DM instance.

At a capped vertex three distinct colours mean equality, a single colour
means exact one. The caller may supply a decision procedure on ordinary
pinned irreducible cubic tripartite instances. Otherwise use a finite table
on small atoms and the checked cubic test on a standard larger root.
"""
from collections import defaultdict
from itertools import combinations
from pinned_one_in_three_on_an_irreducible_cubic_prism import prism, one_in_three, self_reduce
from complete_the_signed_triples_by_cubic_linear_algebra import cubic
from rainbow_matchings_in_the_compact_sat_source import RainbowSource


def graph(T):
    n = len(T)
    assert n%3==0
    return {3*i+c:(i,n+c*(n//3)+v) for i,t in enumerate(T) for c,v in enumerate(t)}


def adjacency(G):
    A = defaultdict(dict)
    for e,(u,v) in G.items():
        A[u][e] = v
        A[v][e] = u
    if any(len(row)!=3 or len(set(row.values()))!=3 for row in A.values()):
        raise ValueError("require simple cubic")
    if any(len({e%3 for e in row})==2 for row in A.values()):
        raise ValueError("uncoloured cap")
    return A


def cut(G):
    """Find a smallest side of a nontrivial three-edge cut, if any."""
    A = adjacency(G)
    todo = [min(A)]
    par = {todo[0]:None}
    tree = set()
    for i in todo:
        for e,j in A[i].items():
            if j not in par:
                par[j] = e,i
                todo.append(j)
                tree.add(e)
    if len(par)!=len(A):
        raise ValueError("disconnected")
    d = dict.fromkeys(A,0)
    cols = {}
    for k,e in enumerate(set(G)-tree):
        i,j = G[e]
        cols[e] = 1<<k
        d[i] ^= cols[e]
        d[j] ^= cols[e]
    for i in reversed(todo[1:]):
        e,j = par[i]
        cols[e] = d[i]
        d[j] ^= d[i]
    back = {x:e for e,x in cols.items()}
    if len(back)!=len(cols) or 0 in back:
        raise ValueError("one- or two-edge cut")
    best = None
    for (e,x),(f,y) in combinations(cols.items(),2):
        g = back.get(x^y)
        if g is None or g<max(e,f):
            continue
        if set(G[e])&set(G[f]):
            continue
        K = tuple(sorted((e,f,g)))
        todo = [G[e][0]]
        seen = set(todo)
        for i in todo:
            for a,j in A[i].items():
                if a not in K and j not in seen:
                    todo.append(j)
                    seen.add(j)
        if 2*len(seen)>len(A):
            seen = set(A)-seen
        if best is None or (len(seen),K)<(len(best[0]),best[1]):
            best = seen,K
    return best


def capped(G,V):
    z = max(max(t) for t in G.values())+1
    return {e:tuple(v if v in V else z for v in ends)
            for e,ends in G.items() if any(v in V for v in ends)}


def patterns(K):
    colours = {e%3 for e in K}
    if len(colours)==3:
        return [(0,0,0),(1,1,1)]
    assert len(colours)==1
    return [(1,0,0),(0,1,0),(0,0,1)]


def verify(G,P,W):
    assert G.keys()==W.keys()
    assert all(x in (0,1) for x in W.values())
    assert all(W[i]==v for i,v in P.items())
    for J in adjacency(G).values():
        assert tuple(W[e] for e in J) in patterns(list(J))


def quotient(G,P):
    A = adjacency(G)
    parent = {i:i for i in G}
    def name(i):
        while i!=parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    constraints = []
    for J in A.values():
        a,b,c = J
        if a%3==b%3:
            constraints.append((a,b,c))
        else:
            for e in (b,c):
                parent[name(e)] = name(a)
    label = {i:name(i) for i in G}
    F = defaultdict(set)
    for i,v in P.items():
        F[label[i]].add(v)
    rows = []
    for J in constraints:
        row = tuple(label[i] for i in J)
        if len(set(row))==1:
            return
        if len(set(row))==2:
            for v in set(row):
                F[v].add(int(row.count(v)==1))
        else:
            rows.append(row)
    if any(len(t)>1 for t in F.values()):
        return
    return label,rows,{i:next(iter(t)) for i,t in F.items()}


def standard(G,P):
    A = adjacency(G)
    names = {v:j for j,v in enumerate(i for i,J in A.items()
                                       if len({e%3 for e in J})==3)}
    sizes = [0]*3
    table = [[None]*3 for _ in names]
    position = {}
    for i,J in A.items():
        if i in names:
            continue
        c = next(iter(J))%3
        for e,j in J.items():
            if j not in names:
                return
            position[e] = names[j]
            table[names[j]][c] = sizes[c]
        sizes[c] += 1
    if len(position)!=len(G) or len(set(sizes))!=1:
        return
    T = list(map(tuple,table))
    if len(T)!=len(set(T)):
        return
    return T,position


def atom(G,P,log,decision=None,small=62):
    raw = standard(G,P)
    if raw is not None:
        T,loc = raw
        log.append(("ordinary",len(T)))
        if decision is not None:
            H = {loc[i]:v for i,v in P.items()}
            if any(H[loc[i]]!=v for i,v in P.items()):
                return
            J = self_reduce(T,H,decision)
            if J is None:
                return
        else:
            trials = cubic(T,len(T)//3)
            if trials is None:
                raise ValueError("outside cubic rank test")
            J = next((U for U in trials if all((loc[i] in U)==v for i,v in P.items())),None)
            if J is None:
                return
        W = {e:int(loc[e] in J) for e in G}
    else:
        data = quotient(G,P)
        if data is None:
            return
        label,R,F = data
        used = set(i for J in R for i in J)
        fixed = {i:v for i,v in F.items() if i in used}
        log.append(("mixed",len(G)//3,len(R),len(used)))
        if not R:
            chosen = set()
        elif decision is not None:
            T,H,up,down = prism(R,fixed)
            J = self_reduce(T,H,decision)
            if J is None:
                return
            chosen = down(J)
            assert up(chosen)==J
        elif len(used)<=small:
            chosen = one_in_three(R,fixed)
            if chosen is None:
                return
        else:
            raise ValueError("outside bounded mixed atom")
        chosen.update(i for i,b in F.items() if b)
        W = {e:int(label[e] in chosen) for e in G}
    verify(G,P,W)
    return W

def solve(G,P,log,decision=None,small=62):
    """None for an actual contradiction. ValueError for an unmet check."""
    original,fixed = G,P
    back = []
    while (split:=cut(G)) is not None:
        side,K = split
        child = capped(G,side)
        assert cut(child) is None
        rest = capped(G,set(adjacency(G))-side)
        live = {}
        for b in patterns(K):
            H = dict(zip(K,b))
            if any(e in P and P[e]!=x for e,x in H.items()):
                continue
            H.update((e,x) for e,x in P.items() if e in child)
            W = atom(child,H,log,decision,small)
            if W is not None:
                live[b] = W
        log.append(("cut",len(side),len(patterns(K)),tuple(live)))
        if not live:
            return
        back.append((K,live))
        G = rest
        P = {e:v for e,v in P.items() if e in G}
        for j,e in enumerate(K):
            S = {b[j] for b in live}
            if len(S)==1:
                P[e] = next(iter(S))
    W = atom(G,P,log,decision,small)
    if W is None:
        return
    for K,live in reversed(back):
        W.update(live[tuple(W[e] for e in K)])
    verify(original,fixed,W)
    return W


def read(rows,requests=(),*,decision=None,small=62,log=None):
    """Requests are public signed literals on the rare sites."""
    if log is None:
        log = []
    M = RainbowSource(rows,allow_disconnected=True)
    labels = {}
    for i,((r,s),core) in enumerate(zip(M.local,M.source.cores)):
        sign = -1 if r&s else 1
        a = sign*core.sites[r.bit_length()-1]
        labels[a] = (i,1)
        labels[-a] = (i,0)
    P = {}
    for a in requests:
        i,v = labels[a]
        if i in P and P[i]!=v:
            return
        P[i]=v
    W = solve(graph(M.triples),{3*i:v for i,v in P.items()},log,decision,small)
    if W is None:
        return
    word = M.old_word({i for i in range(len(M.triples)) if W[3*i]},pay=False)
    assert all(any(word[abs(a)]==int(a>0) for a in J) for J in rows)
    assert all(word[abs(a)]==int(a>0) for a in requests)
    return word
