"""All joint terminal readings in a mixed cubic ternary circulant of squares.

The table uses coordinates at the left end of each old arc. The second
coordinate at the open arc is transported back before comparing for closure.
"""
from collections import defaultdict
import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_overlapping_squares_of_a_ternary_transport import partitions, frames


def ordering(data, e):
    n = len(data)
    if n < 5:
        return None
    dest = {v: i for i, (_, P, _) in enumerate(data) for v in P[:2]}
    if e not in dest:
        return None
    out = [{dest[u], dest[v]} for _, (_, _, u, v), _ in data]
    if any(len(B) != 2 for B in out):
        return None
    nex = []
    for S in out:
        choices = [j for j in S if S & out[j]]
        if len(choices) != 1:
            return None
        nex.append(choices[0])
    row = [dest[e]]
    for _ in range(n-1):
        row.append(nex[row[-1]])
    if len(set(row)) != n:
        return None
    if any(out[v] != {row[(j+1)%n], row[(j+2)%n]} for j,v in enumerate(row)):
        return None
    return row


def table(E, data, e, interior=None):
    order = ordering(data, e)
    if order is None:
        return None
    extra = len(E)
    # Replace e by two distinct terminal names, keeping the old coordinates.
    D = {(): (1,None)}
    active = set()
    peak = 1
    for i in order:
        edges, P, H = data[i]
        Q = tuple(extra if j < 2 and u == e else u for j,u in enumerate(P))
        U = [f.compose(h, f.perm(E,u)) if j < 2 else h
             for j,(u,h) in enumerate(zip(P,H))]
        shared = sorted(active & set(Q))
        active ^= set(Q)
        assert len(active) <= 6
        use = sorted(active)
        local = defaultdict(list)
        for state, inside in f.STATES.items():
            if interior is not None:
                g,x = interior
                if g in edges:
                    j = edges.index(g)
                    if H[2+j//2][x] != inside[j]:
                        continue
            patch = {q: h.index(y) for q,h,y in zip(Q,U,state)}
            local[tuple(patch[k] for k in shared)].append(patch)
        N = {}
        for key,(count,path) in D.items():
            old = dict(key)
            for patch in local[tuple(old[k] for k in shared)]:
                now = tuple((k,patch[k] if k in patch else old[k]) for k in use)
                prev,trace = N.get(now,(0,(patch,path)))
                N[now] = (prev+count,trace)
        D = N
        peak = max(peak,len(D))
    assert active == {e,extra}
    return {(a,b): row for ((_,a),(_,b)),row in D.items()}, peak


def join(E, data, path):
    X = {}
    while path:
        patch,path = path
        X.update(patch)
    X.pop(len(E))
    sol = f.total(f.L(0), *(f.L(e+1,x) for e,x in X.items()))
    return f.lift(E, data, list(f.port_rows(E, data)), sol)


def search(T, request=None, log=None):
    raw = f.identify(T, parallel=True)
    if raw is None:
        return None
    sides,E = raw
    if request is not None:
        g = T[request][2]
        x = next(a for (a,b),j in E[g][2].items() if j==request)
    for P in partitions(sides,E):
        count,data = frames(E,P)
        if not count:
            continue
        external = {p for _,Q,_ in data for p in Q[2:]}
        pin = request is not None and g in external
        e = g if pin else min(external)
        inner = (g,x) if request is not None and not pin else None
        result = table(E,data,e,inner)
        if result is None:
            continue
        S,peak = result
        if log is not None:
            log.append((len(P),peak,tuple(S.get((a,b),(0,))[0] for a in range(3) for b in range(3))))
        for (a,b),(mass,path) in S.items():
            if a==b and (not pin or a==x):
                J = join(E,data,path)
                assert request is None or request in J
                return J
        return False
    return None


def read(C, literal=None, log=None):
    try:
        M = f.RainbowSource(C)
    except ValueError:
        return None
    rare = {}
    for i,(s,(b,m)) in enumerate(zip(M.source.cores,M.local)):
        rare[s.sites[b.bit_length()-1]*(-1 if m&b else 1)] = i
    if literal is not None and literal not in rare:
        return None
    J = search(M.triples, rare.get(literal), log)
    if not J:
        return J
    W = M.old_word(J,pay=False)
    assert literal is None or W[abs(literal)] == int(literal>0)
    assert all(any(W[abs(a)]==int(a>0) for a in row) for row in C)
    return W
