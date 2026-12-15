"""Test the two boundary pairings on a publicly found chain of disjoint squares."""
from collections import defaultdict
from itertools import combinations, permutations
from three_fixed_colours_on_a_bipartite_cubic_graph import rainbow


def chains(E,ids):
    A = defaultdict(list)
    for i,e in enumerate(E):
        for x in e:
            A[x].append(i)
    def other(i,u):
        return E[i][0]^E[i][1]^u
    pairs = defaultdict(int)
    for u in set(v for v,w in E):
        for a,b in combinations(A[u],2):
            pairs[tuple(sorted((other(a,u),other(b,u))))] += 1
    for r,s in pairs:
        if r==s or pairs[r,s]<2:
            continue
        common = {other(i,r) for i in A[r]} & {other(i,s) for i in A[s]}
        for u,v in combinations(sorted(common),2):
            incoming = [[i for i in A[t] if other(i,t) not in (r,s)] for t in (u,v)]
            if not all(len(J)==1 for J in incoming):
                continue
            head = tuple(J[0] for J in incoming)
            chain = []
            seen = set()
            cur = head
            while True:
                L = [E[i][0] for i in cur]
                stuck = L[0]==L[1] or any(x in seen for x in L)
                if stuck:
                    break
                nxt = [[i for i in A[x] if i not in cur] for x in L]
                R = sorted(E[i][1] for i in nxt[0])
                if len(set(R))!=2 or sorted(E[i][1] for i in nxt[1])!=R or set(R)&seen:
                    break
                inner = tuple(i for J in nxt for i in J)
                ends = tuple(i for y in R for i in A[y] if i not in inner)
                if len(ends)!=2 or set(cur+inner+ends).intersection(ids):
                    break
                seen.update(L+R)
                chain.append((cur,inner,ends))
                if not any(E[i][1] in seen for i in head) and not any(E[i][0] in seen for i in ends):
                    yield tuple(chain)
                cur = ends


def checked(E,ids,log=None):
    """One chain of any length. A decline on one pairing cannot exclude."""
    if log is None:
        log = []
    ans = rainbow(E,ids,log)
    if ans is not None:
        return ans
    return paired(E,ids,log)


def paired(E,ids,log):
    for chain in sorted(chains(E,ids),key=len,reverse=True):
        head = chain[0][0]
        tail = chain[-1][-1]
        gone = {i for step in chain for group in step for i in group}
        keep = [i for i in range(len(E)) if i not in gone]
        fixed = tuple(keep.index(e) for e in ids)
        decided = True
        for p in ((0,1),(1,0)):
            pairs = [E[i] for i in keep]+[(E[t][0],E[head[p[j]]][1]) for j,t in enumerate(tail)]
            vertices = {x:i for i,x in enumerate(sorted({v for e in pairs for v in e}))}
            G = [(vertices[a],vertices[b]) for a,b in pairs]
            X = rainbow(G,fixed)
            log.append(("square",len(chain),p,X is not None and bool(X),X is None))
            if X is None:
                decided = False
                continue
            if X is False:
                continue
            out = dict(zip(keep,X[:-2]))
            for j,t in enumerate(tail):
                out[t] = out[head[p[j]]] = X[j-2]
            for cur,inner,ends in chain:
                if ends!=tail:
                    out.update({a:out[b] for a,b in zip(ends,cur)})
                verts = {v for i in inner for v in E[i]}
                def valid():
                    return all({out[i] for i in cur+inner+ends if v in E[i]}=={0,1,2} for v in verts)
                from itertools import product
                for labels in product(range(3),repeat=4):
                    out.update(zip(inner,labels))
                    if valid():
                        break
                else:
                    raise AssertionError("unrealized multiset")
            assert len(out)==len(E) and [out[i] for i in ids]==[0,1,2]
            return [out[i] for i in range(len(E))]
        if decided:
            return False
    return None
