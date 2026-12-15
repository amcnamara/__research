"""Separate fixed-size uniform equality pieces from signed compact clauses.

The supplied input to read is the signed row list only. An explicit small-piece
cap controls exact enumeration. No assertion of completeness beyond the test.
"""
from collections import defaultdict
from itertools import combinations, chain
from random import Random

from check_unconditioned_three_occurrence_native_sources import transformed, literal_score
from complete_the_signed_triples_by_cubic_linear_algebra import cubic
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows, buckets


def classes(T,q):
    """Fundamental cycle columns in the first two shores, by original edge ID."""
    adj = [[] for _ in range(2*q)]
    for i,(u,v,_) in enumerate(T):
        adj[u].append((v+q,i))
        adj[v+q].append((u,i))
    parent = {0:None}
    order = [0]
    col = [0]*len(T)
    for u in order:
        for v,i in adj[u]:
            if v not in parent:
                parent[v] = u,i
                order.append(v)
                col[i] = None
    if len(order)!=len(adj):
        raise ValueError("disconnected first two shores")
    total = [0]*len(adj)
    for i,(u,v,_) in enumerate(T):
        if col[i] is not None:
            col[i] = 1<<i
            total[u] ^= col[i]
            total[v+q] ^= col[i]
    for u in reversed(order[1:]):
        v,i = parent[u]
        col[i] = total[u]
        total[v] ^= total[u]
    assert not total[0]
    groups = defaultdict(list)
    for i,x in enumerate(col):
        if not x:
            raise ValueError("bridge")
        groups[x].append(i)
    return adj, [g for g in groups.values() if len(g)>1]


def pieces(T,q,cap,log):
    adj,groups = classes(T,q)
    log.append(("classes",len(groups),max(map(len,groups),default=1)))
    cand = defaultdict(set)
    for group in groups:
        for i,j in combinations(group,2):
            for start in (T[i][0],T[i][1]+q):
                # Explore each side, stopping if the number of incident triples
                # exceeds the local enumeration budget.
                todo, seen, touch = [start], {start}, set()
                for u in todo:
                    for v,e in adj[u]:
                        touch.add(e)
                        if e not in (i,j) and v not in seen:
                            todo.append(v)
                            seen.add(v)
                    if len(touch)>cap:
                        break
                else:
                    if len(touch)>1:
                        cand[len(touch)].add(frozenset(touch))
    log.append(("sizes",sorted((k,len(s)) for k,s in cand.items())))
    for k in sorted(cand,reverse=True):
        if k*len(cand[k])==len(T) and len(set.union(set(),*cand[k]))==len(T):
            yield sorted(cand[k],key=min)


def extensions(piece, inside, ports):
    """Exact table on all three named ports. Every variable has an internal use."""
    cover = {i:0 for i in piece}
    for r,row in enumerate(inside):
        for i in row:
            cover[i] |= 1<<r
    if not all(cover.values()):
        return None
    out = {}
    def visit(left,chosen):
        if not left:
            key = tuple(int(i in chosen) for i in ports)
            if len(set(key))!=1 or key[0] in out:
                return False
            out[key[0]] = frozenset(chosen)
            return True
        best = None
        todo = left
        while todo:
            h = todo & -todo
            avail = [i for i in inside[h.bit_length()-1] if cover[i]&left==cover[i]]
            if not avail:
                return True
            if best is None or len(avail)<len(best):
                best = avail
                if len(best)==1:
                    break
            todo ^= h
        return all(visit(left^cover[i],chosen+[i]) for i in best)
    if visit((1<<len(inside))-1,[]) and len(out)==2:
        return out


def contract(T,P):
    owner = {x:j for j,C in enumerate(P) for x in C}
    internal = [[] for _ in P]
    ports = [[None]*3 for _ in P]
    small = [[None]*3 for _ in P]
    q,rem = divmod(len(P),3)
    if rem:
        return
    for c in range(3):
        ext = 0
        for row in buckets(T,range(len(T)),c).values():
            ids = {owner[x] for x in row}
            if len(ids)==1:
                internal[ids.pop()].append(row)
                continue
            if len(ids)!=3:
                return
            for x in row:
                j = owner[x]
                if ports[j][c] is not None:
                    return
                ports[j][c] = x
                small[j][c] = ext
            ext += 1
        if ext!=q:
            return
    tables = []
    for C,U,B in zip(P,internal,ports):
        if None in B or len(set(B))!=3:
            return
        table = extensions(C,U,B)
        if table is None:
            return
        tables.append(table)
    return list(map(tuple,small)),tables


def read(rows, cap=361, log=None):
    if log is None:
        log = []
    model = RainbowSource(rows)
    T = model.triples
    for P in pieces(T,model.q,cap,log):
        trial = contract(T,P)
        if trial is None:
            continue
        small,tables = trial
        log.append(("ports",len(P),len(P[0])))
        choices = cubic(small,len(P)//3,log=log)
        if choices is None:
            continue
        def lift(J):
            return set(chain.from_iterable(t[int(i in J)] for i,t in enumerate(tables)))
        return model,[lift(J) for J in choices],P

def expand(old, n, ports, layers):
    U = [[None]*3 for _ in range(n*len(old))]
    for c,layer in enumerate(layers):
        inside = len(old)*len(layer)
        for i,x in enumerate(old):
            for j,row in enumerate(layer):
                for v in row:
                    U[n*i+v][c] = i*len(layer)+j
            U[n*i+ports[c]][c] = inside+x[c]
    return list(map(tuple,U))


def check(g, old, n, ports, layers, seed, count, physical=None):
    T = expand(old,n,ports,layers)
    rows, signs = transformed(printed_rows(len(T)//3,T),Random(seed))
    log = []
    trial = read(rows, log=log)
    print("size",g,n,len(T),len(rows),seed,log[:3],flush=True)
    assert trial is not None
    model, choices, P = trial
    assert len(choices)==len({frozenset(J) for J in choices})==count
    # Only the independent checks below use the input names.
    index = {abs(signs[3*i+1]):i for i in range(len(T))}
    original = []
    for core,(bit,s) in zip(model.source.cores,model.local):
        original.append(index[core.sites[bit.bit_length()-1]])
    assert all(len(C)==n and len({original[i]//n for i in C})==1 for C in P)
    from visible_sharing import kernel_basis
    from three_shore_exact_covers_from_equal_kernel_columns import kernel_signatures
    k = len(kernel_basis([sum(1<<x for x in row) for layer in layers for row in layer],n))
    d = kernel_signatures(old,len(old)//3)[2]
    print("parity",k,d+(k-1)*len(old),"to",d)
    words = []
    for J in choices:
        W = model.old_word(J,pay=False)
        assert not literal_score(rows,W)
        U = {original[i] for i in J}
        pre = {i for i in range(len(old)) if n*i+ports[0] in U}
        assert len(pre)*3==len(old) and all({old[i][j] for i in pre}==set(range(len(pre))) for j in range(3))
        if not words and physical is not None:
            from choosing_a_parity_branch_on_mixed_pigeonhole_guards import Field, Selector, probe
            sign = seed-37
            S = Selector(W,rows,sign)
            pos = 2*len(W)
            assert S.variables[pos:pos+2]==bytes((1-sign,sign))
            probe(Field(S.Q),S)
            physical.append(S.variables[pos+1])
        words.append(pre)
    assert len(set(map(frozenset,words)))==count
    print("covers",len(words),"original first three", [sum(i in W for W in words) for i in range(3)],"charge",log[-1],flush=True)
    return words


if __name__=="__main__":
    from testing_unique_matching_extensions_at_girth_eight_and_ten import cap, SOCKETS, triples
    from choosing_a_parity_branch_on_mixed_pigeonhole_guards import controls, calls, packet
    controls()
    bits = []
    for g,D in SOCKETS.items():
        labels,p,l = cap(D)
        for seed in (37,38):
            W = check(g,triples(),len(labels),p,l,seed,35,bits if g==10 else None)
            assert [sum(i in A for A in W) for i in range(3)]==[13,0,22]
    calls(packet(),bits)
