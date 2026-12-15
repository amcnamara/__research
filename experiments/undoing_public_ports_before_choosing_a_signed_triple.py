"""Recover a whole layer of three-port replacements or stop at the current rows."""
from collections import defaultdict
from itertools import permutations, product

from complete_the_signed_triples_by_cubic_linear_algebra import cubic
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets
from three_shore_exact_covers_from_equal_kernel_columns import incidence_rows


def invert(T):
    """T maps persistent offer numbers to current triples.

    A vertex is a shore and the set of its three incident edge names.
    A contraction stores one internal completion for each boundary choice.
    """
    q = len(T)//3
    if q % 5:
        return None
    incidence_rows(list(T.values()),q)
    ends = {}
    adj = defaultdict(dict)
    local = defaultdict(set)
    for side in (0,1):
        for a, J in buckets(T,T.keys(),side).items():
            name = tuple(sorted(T[i][2] for i in J))
            if len(set(name)) != 3:
                return None
            ends[side,a] = side,name
            local[side,name].add(a)
    if not all(len(S)==3 for S in local.values()):
        return None
    E = buckets(T,T.keys(),2)
    for e, J in E.items():
        pair = {tuple(ends[s,T[i][s]] for s in (0,1)) for i in J}
        if len(pair)!=1 or any(len({T[i][s] for i in J})!=3 for s in (0,1)):
            return None
        (a,b), = pair
        if b in adj[a]:
            return None
        adj[a][b] = adj[b][a] = e
    twins = defaultdict(list)
    for u in adj:
        twins[tuple(sorted(adj[u]))].append(u)
    used, removed, tables = set(), set(), []
    labels = [{},{}]
    counts = [0,0]
    for ports, us in twins.items():
        if len(us)!=2:
            continue
        block = set(ports) | set(us)
        if block & used:
            return None
        used.update(block)
        s = ports[0][0]
        external = []
        for p in ports:
            (v,) = set(adj[p])-set(us)
            external.append(E[adj[p][v]])
        # Check the entire three-port table, including the actual edge indices.
        choices = []
        for u in us:
            group = [E[adj[u][p]] for p in ports]
            removed.update(i for J in group for i in J)
            choices.append([M for M in product(*group) if len({T[i][1-s] for i in M})==3])
        table = {}
        for U,V in product(*choices):
            if any(T[i][s]==T[j][s] for i,j in zip(U,V)):
                continue
            key = tuple(next(k for k in ext if T[k][s] not in (T[i][s],T[j][s]))
                        for i,j,ext in zip(U,V,external))
            table[key] = U+V
        for B,C in product(*[permutations(J) for J in external[1:]]):
            lab = {v:k for J in [external[0],B,C] for k,v in enumerate(J)}
            if set(table)=={I for I in product(*external) if len({lab[i] for i in I})==3}:
                break
        else:
            return None
        labels[s].update((i,3*counts[s]+k) for i,k in lab.items())
        counts[s] += 1
        tables.append((external,table))
    if used!=set(adj):
        return None
    surviving = sorted(set(T)-removed)
    old = {e:j for j,e in enumerate(sorted({T[i][2] for i in surviving}))}
    R = {i:(labels[0][i],labels[1][i],old[T[i][2]]) for i in surviving}
    incidence_rows(list(R.values()),q//5)

    def back(J):
        W = set(J)
        for boundary,table in tables:
            key = tuple(next(i for i in G if i in J) for G in boundary)
            W.update(table[key])
        return W

    return R,back


def read(C, log=None, pins=(), *, cap=3, max_free=36):
    """Return a signed receiver and representative (cover, word) pairs.

    Pins are signed public literals asserting a rare choice. Keep a layer if
    contracting it would hide a pin. [] certifies emptiness, None is outside.
    """
    if log is None:
        log = []
    model = RainbowSource(C)
    rare = {}
    for i,(core,(bit,mask)) in enumerate(zip(model.source.cores,model.local)):
        j = bit.bit_length()-1
        rare[core.sites[j] * (-1 if mask & bit else 1)] = i
    want = [rare[p] for p in pins]
    T = dict(enumerate(model.triples))
    restore = []
    while (step:=invert(T)) is not None:
        R,back = step
        if not set(want)<=R.keys():
            break
        log.append(("contract",len(T)//3,len(R)//3))
        restore.append(back)
        T = R
    ids = list(T)
    pins0 = [ids.index(p) for p in want]
    res = cubic(list(T.values()),len(T)//3,pins0,cap,log,max_free)
    if res is None:
        return model,None
    rows = incidence_rows(model.triples,model.q)
    result = []
    for U in res:
        J = {ids[i] for i in U}
        for lift in reversed(restore):
            J = lift(J)
        assert set(want)<=J and all(len(J.intersection(r))==1 for r in rows)
        W = model.old_word(J)
        assert all(W[abs(p)]==int(p>0) for p in pins)
        assert all(any(W[abs(p)]==int(p>0) for p in row) for row in C)
        result.append((J,W))
    return model,result
