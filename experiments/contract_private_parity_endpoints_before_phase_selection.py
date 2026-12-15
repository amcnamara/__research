"""Recover a full word when every passive site belongs to one direction.

Selectors and whole words on the old sites are bit masks. Neither the active
sites nor the endpoint partition nor an elimination order are supplied.
"""
from collections import defaultdict
from itertools import combinations

from implication_pair_selection import solve_binary
import affine_projections_before_selecting_hidden_parity_defaults as raw


def conditional_table(rows,c,d):
    """Fix the smaller target selector to zero by local complementation.

    For each target parity and source word, store one consistent private
    filling or no entry. Edges are simple parity equations, repetitions allowed.
    """
    p = d & -d
    q = d ^ p
    table = [{},{}]
    for word in (0,c,c & -c,c ^ (c & -c)):
        adj = defaultdict(list)
        for i,b,u,v,e in rows:
            if bool(word&i)==b:
                adj[u].append((v,e))
                adj[v].append((u,e))
        for t in range(2):
            fixed = {p:0,q:t}
            todo = [p,q]
            ok = True
            for root in [p]+list(adj):
                if root not in fixed:
                    todo.append(root)
                    fixed[root] = 0
                while todo and ok:
                    a = todo.pop()
                    for h,e in adj.get(a,()):
                        b = fixed[a]^e
                        if h in fixed:
                            if b!=fixed[h]:
                                ok = False
                                break
                        else:
                            fixed[h] = b
                            todo.append(h)
            if ok:
                table[t][word] = sum(i for i in fixed if fixed[i] and not i&d)
    return table


def inputs(n,H):
    S = raw.links(n,H)
    if S is None:
        return None
    labels = sum(S)
    A = {}
    owner = {}
    for k,g in enumerate(raw.parts(S),1):
        A[k] = g & labels
        if A[k].bit_count()!=2:
            return None
        for i in raw.bits(g):
            owner[1<<i] = k
    rows = defaultdict(list)
    private = defaultdict(int)
    parents = {}
    for i,arms in S.items():
        c = owner[i]
        for b,arm in enumerate(arms):
            for f in arm:
                m,e = f>>1,f&1
                u = m & -m
                v = m^u
                d = owner[u]
                if c==d:
                    return None
                for x in (u,v):
                    if x not in S and parents.setdefault(x,c)!=c:
                        return None
                private[c,d] |= m & ~labels
                rows[c,d].append((i,b,u,v,e))
    return A,rows,private


def literal(k,t):
    return k if t else -k


def decide(n,H,log=None):
    spec = inputs(n,H)
    if spec is None:
        return "OPEN",None
    A,rows,private = spec
    clauses,requests,profiles = [],defaultdict(list),{}
    for (c,d),group in rows.items():
        table = conditional_table(group,A[c],A[d])
        profiles[c,d] = table
        for t,options in enumerate(table):
            # Each option here is a complete word of the source pair.
            skip = literal(d,1-t)
            if not options:
                clauses.append((skip,skip))
                continue
            if len(options)==4:
                continue
            parities = {w.bit_count()%2 for w in options}
            if len(parities)!=1:
                return "OPEN",None
            par, = parities
            clauses.append((skip,literal(c,par)))
            if len(options)==1:
                requests[c].append((skip,next(iter(options))))
    for demands in requests.values():
        clauses.extend((i,j) for (i,u),(j,v) in combinations(demands,2) if u!=v)
    if log is not None:
        log.update(bits=len(A),directions=len(rows),constraints=len(clauses),
                   private=sum(h.bit_count() for h in private.values()),
                   singletons=sum(map(len,requests.values())))
    answer = solve_binary(len(A),clauses)
    if answer is None:
        return "NO",None
    word = 0
    for c,m in A.items():
        forced = {x for j,x in requests[c] if (j>0)!=(abs(j) in answer)}
        assert len(forced)<=1
        word |= next(iter(forced),(m & -m) if c in answer else 0)
    for (c,d),table in profiles.items():
        part = table[int(d in answer)][word & A[c]]
        if word & (A[d] & -A[d]):
            part ^= private[c,d]
        word |= part
    assert all(word&m!=v for m,v in H)
    return "YES",word


def public(N,polys,trace=None):
    for r in raw.presentations(raw.recover(N,polys)):
        verdict,w = decide(r.chart.n,raw.corner_list(r),trace)
        if verdict=="NO":
            return verdict,None
        if verdict=="YES":
            out = r.lift(w)
            assert not raw.values(polys,raw.point(N,out))
            return verdict,out
    return "OPEN",None
