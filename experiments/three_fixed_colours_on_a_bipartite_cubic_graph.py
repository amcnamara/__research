"""Three indexed edges prescribed to distinct colours. Return a list, False, or None."""
import networkx as nx


def matching(E,yes,no):
    occupied = {v for i in yes for v in E[i]}
    if len(occupied)!=2*len(yes) or not yes.isdisjoint(no):
        return
    G = nx.Graph()
    left = {u for u,_ in E}-occupied
    G.add_nodes_from(left)
    G.add_nodes_from({v for _,v in E}-occupied)
    for i,(u,v) in enumerate(E):
        if u not in occupied and v not in occupied and i not in no:
            G.add_edge(u,v,name=i)
    M = nx.bipartite.maximum_matching(G,top_nodes=left)
    if len(M)==len(G):
        return yes|{G[x][M[x]]["name"] for x in left}


def attempt(E,ids,J,k):
    """Choose the two alternating classes, or return a forced-conflict path."""
    L = [[] for _ in range(len(E)*2//3)]
    out = [-1]*len(E)
    for i,(u,v) in enumerate(E):
        if i in J:
            out[i] = k
        else:
            L[u].append(i)
            L[v].append(i)
    assert all(len(x)==2 for x in L)
    a,b = [(e,c) for c,e in enumerate(ids) if c!=k]
    for start,c in [a,b]+[(i,a[1]) for i in range(len(E)) if i!=b[0]]:
        if out[start]!=-1:
            if start==b[0] and out[start]!=b[1]:
                assert path[0]==a[0]
                h = path.index(start)
                return None,(path[1:h],path[h+1:])
            continue
        path = [start]
        out[start] = c
        u = E[start][0]
        while True:
            i,j = L[u]
            e = i^j^path[-1]
            if e==start:
                break
            out[e] = 3-k-out[path[-1]]
            path.append(e)
            u ^= E[e][0]^E[e][1]
    assert [out[i] for i in ids]==[0,1,2]
    return out,None


def support(E,yes,no,J):
    """Union of matchings with the yes edges and avoiding the no edges."""
    occupied = {v for i in yes for v in E[i]}
    via = {v:i for i in J for v in E[i]}
    arcs = {i:(via[u],via[v]) for i,(u,v) in enumerate(E)
            if i not in no and u not in occupied and v not in occupied}
    G = nx.DiGraph()
    G.add_edges_from(arcs.values())
    part = {i:k for k,S in enumerate(nx.strongly_connected_components(G)) for i in S}
    return yes|{i for i,(u,v) in arcs.items() if part[u]==part[v]}


def rainbow(E,ids,log=None,*,rounds=None):
    """Three distinct indices. The endpoints on opposite sides have disjoint
    numbers together filling range(2*len(E)//3). No infeasibility inferred
    from a failed trial without the forced-path or no-matching certificate.
    """
    if log is None:
        log = []
    supports = []
    for k,e in enumerate(ids):
        no = set(ids)-{e}
        turn = 0
        while True:
            J = matching(E,{e},no)
            if J is None:
                log.append(("empty",k,len(no)))
                return False
            answer,bad = attempt(E,ids,J,k)
            if answer:
                log.append(("hit",k,turn))
                return answer
            U = support(E,{e},no,J)
            if any(U.isdisjoint(P) for P in bad):
                log.append(("unavoidable",k,turn,tuple(next(P for P in bad if U.isdisjoint(P)))))
                return False
            if rounds is not None and turn>=rounds:
                break
            turn += 1
            delete = []
            order = list(dict.fromkeys(x for P in sorted(bad,key=len) for x in P if x in U))
            for x in order+sorted(U-set(order)-{e}):
                K = matching(E,{e,x},no)
                assert K is not None
                result,paths = attempt(E,ids,K,k)
                if result:
                    log.append(("probe",k,x,turn))
                    return result
                V = support(E,{e,x},no,K)
                if any(V.isdisjoint(P) for P in paths):
                    delete.append(x)
            if not delete:
                log.append(("stable",k,turn,len(U)))
                break
            no.update(delete)
            log.append(("delete",k,turn,tuple(delete)))
        supports.append(U)
    return merge(E,ids,supports,log)


def merge(E,ids,supports,log):
    """All singleton and binary choices must admit one common assignment."""
    from implication_pair_selection import solve_binary
    from itertools import combinations
    domains = [[c for c,S in enumerate(supports) if e in S] for e in range(len(E))]
    unseen = [i for i,t in enumerate(domains) if len(t)==0]
    if unseen:
        log.append(("missing-edge",tuple(unseen)))
        return False
    G = [[] for _ in range(len(E)*2//3)]
    for i,(u,v) in enumerate(E):
        G[u].append(i)
        G[v].append(i)
    # A one-element list uses position zero. Clauses forbid a shared
    # endpoint from choosing the same colour on both occurrences.
    binary = [len(S)<=2 for S in domains]
    pairs = []
    for row in G:
        for e,f in combinations(row,2):
            if binary[e] and binary[f]:
                for i,x in enumerate(domains[e]):
                    for j,y in enumerate(domains[f]):
                        if x==y:
                            pairs.append(((e+1)*(1-2*i),(f+1)*(1-2*j)))
    X = solve_binary(len(E),pairs,[-(e+1) for e,D in enumerate(domains) if len(D)==1])
    if X is None:
        log.append(("binary-conflict",sum(binary),len(pairs)))
        return False
    if not all(binary):
        log.append(("outside",binary.count(False)))
        return None
    ans = [D[int(e+1 in X)] for e,D in enumerate(domains)]
    assert [ans[x] for x in ids]==[0,1,2] and all(len({ans[x] for x in R})==3 for R in G)
    log.append(("binary",len(E)))
    return ans
