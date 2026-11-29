"""Name synchronization hubs from a tuple of vertices in the anonymous reference graph."""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt

from word_maps_for_anonymous_robust_reprints import actual_hubs


def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


def line_relation(graph, heavy=False):
    """Connect along edges in one equivalence class of opposite sides of four-cycles."""
    index = {v:i for i,v in enumerate(graph)}
    def edge(a,b):
        return (a,b) if index[a]<index[b] else (b,a)
    parent = {edge(u,v):edge(u,v) for u in graph for v in graph[u]}
    def root(e):
        while e != parent[e]:
            parent[e] = parent[parent[e]]
            e = parent[e]
        return e
    def merge(e,f):
        left,right = root(e),root(f)
        if left!=right:
            parent[left] = right

    for u,neighbors in graph.items():
        for v,w in combinations(neighbors,2):
            for z in (graph[v] & graph[w])-{u}:
                merge(edge(u,v),edge(w,z))
                merge(edge(u,w),edge(v,z))
    classes = defaultdict(lambda: defaultdict(set))
    for u,v in parent:
        subgraph = classes[root((u,v))]
        subgraph[u].add(v)
        subgraph[v].add(u)
    related = {v:{v} for v in graph}
    components = []
    for rel in classes.values():
        unseen = set(rel)
        parts = []
        while unseen:
            first = unseen.pop()
            part = {first}
            stack = [first]
            while stack:
                v = stack.pop()
                for w in rel[v]:
                    if w in unseen:
                        unseen.remove(w)
                        part.add(w)
                        stack.append(w)
            parts.append(part)
        if heavy:
            parts = merge_dense_contacts(graph,parts)
        for part in parts:
            for v in part:
                related[v].update(part)
            components.append(part)
    return related,components


def merge_dense_contacts(graph,parts):
    index = {v:i for i,part in enumerate(parts) for v in part}
    contact = Counter((i,index[w]) for v,i in index.items() for w in graph[v]
                      if w in index and i<index[w])
    neighbors = [set() for _ in parts]
    for (a,b),count in contact.items():
        if count>8:
            neighbors[a].add(b)
            neighbors[b].add(a)
    unseen = set(range(len(parts)))
    joined = []
    while unseen:
        first = unseen.pop()
        stack = [first]
        full = set(parts[first])
        while stack:
            for j in neighbors[stack.pop()]:
                if j in unseen:
                    unseen.remove(j)
                    full.update(parts[j])
                    stack.append(j)
        joined.append(full)
    return joined


def rooted_line(graph,first,edge_seeds):
    """The connected component of first in the union of the supplied opposite-edge classes."""
    reached = {frozenset(e) for e in edge_seeds}
    pending = list(reached)
    while pending:
        u,v = pending.pop()
        for w in graph[u]-{v}:
            for z in (graph[v]&graph[w])-{u}:
                e = frozenset((w,z))
                if e not in reached:
                    reached.add(e)
                    pending.append(e)
    neighbors = defaultdict(set)
    for u,v in reached:
        neighbors[u].add(v)
        neighbors[v].add(u)
    result = {first}
    pending = [first]
    while pending:
        for w in neighbors[pending.pop()]-result:
            result.add(w)
            pending.append(w)
    return result


def order_seed_line(graph,relation,first,second,q,steps=(1,2),line=None):
    if line is None:
        line = relation[first] & relation[second]
    if len(line)!=q:
        raise ValueError("the two seed vertices do not expose the required reference line")
    neighbors = {v:graph[v]&line for v in line}
    if steps == (1,2):
        cycle = {v:{w for w in adjacent if len(adjacent & neighbors[w])==2}
                 for v,adjacent in neighbors.items()}
    else:
        cycle = {}
        for v,adjacent in neighbors.items():
            twice = Counter(w for u in adjacent for w in neighbors[u])
            cycle[v] = {w for w,n in twice.items() if n==2 and any(z in twice for z in neighbors[w])}
    if any(len(n)!=2 for n in cycle.values()) or second not in cycle[first]:
        raise ValueError("the seed line does not give the oriented square of a cycle")
    result = [first,second]
    while len(result)<q:
        result.append(next(iter(cycle[result[-1]]-{result[-2]})))
    if len(set(result))!=q or first not in cycle[result[-1]]:
        raise ValueError("the seed line failed to close at the expected side")
    return result


def named_prime_reference(graph,seed,exceptions):
    """Four ordered axis points and nine additional sites name all true hubs on prime sides."""
    q = isqrt(len(graph))
    if q*q!=len(graph) or q<11 or not prime(q) or len(exceptions)!=9:
        raise ValueError("expected a prime-side MGG grid and nine exceptional intersections")
    relation,_ = line_relation(graph)
    h = order_seed_line(graph,relation,*seed[:2],q)
    v = order_seed_line(graph,relation,*seed[2:],q)
    center, = set(h) & set(v)
    extreme = {i for i in range(q) if 2*i%q==0 or (2*i+1)%q==0 or (4*i+1)%q==0}
    regular = [i for i in range(q) if i not in extreme]
    pivot = pow(2,-1,q)
    if center != h[pivot] or center != v[pivot]:
        raise ValueError("the two oriented seed lines have the wrong intersection")
    return name_intersections(graph,relation,h,v,regular,regular,pivot,exceptions,3)


def name_intersections(graph,relation,h,v,regular,peel,pivot,exceptions,missing_limit,*,compact_names=False):
    q = len(h)
    center = h[pivot]
    names = {u:('axis-x',i) for i,u in enumerate(h)}
    names.update({u:('axis-y',i) for i,u in enumerate(v) if u!=center})
    grid = {}
    for x in regular:
        for y in regular:
            if y==pivot:
                u=h[x]
            elif x==pivot:
                u=v[y]
            else:
                u, = (relation[h[x]] & relation[v[y]])-{center}
                names[u] = ('interior',x,y)
            grid[x,y] = u
    for axis in range(2):
        for i in peel:
            j,k = regular[:2]
            u,w = (grid[i,j],grid[i,k]) if axis==0 else (grid[j,i],grid[k,i])
            line = relation[u] & relation[w]
            missing = line-names.keys()
            if len(line)!=q or len(missing)>missing_limit:
                raise ValueError("failed to recover a regular reference line")
            stage = 0
            while missing:
                classes = defaultdict(list)
                for a in missing:
                    signature = tuple(sorted(names[b] for b in (graph[a] & line)-missing))
                    classes[signature].append(a)
                singles = [(sig,part[0]) for sig,part in sorted(classes.items()) if len(part)==1]
                if not singles:
                    # The supplied intersection parameters can finish a resonant line.
                    break
                for rank,(sig,a) in enumerate(singles):
                    names[a] = ('line',axis,i,stage,rank) if compact_names else ('line',axis,i,sig)
                    missing.remove(a)
                stage += 1
    for i,a in enumerate(exceptions):
        if a not in names:
            names[a] = ('exception',i)
    if len(names)!=q*q or len(set(names.values()))!=q*q:
        raise ValueError("the bounded parameter tuple failed to individualize the graph")
    return names


def reference_indices(q):
    if q<64:
        raise ValueError("the exceptional-coordinate test uses side at least 64")
    bad = {t for t in range(q) if min(q//gcd(2*t,q),q//gcd(2*t+1,q))<=8 or (4*t+1)%q==0
           or min(gcd(2*t,q),gcd(2*t+1,q))>1}
    return peeling_indices(q,bad,all_regular=q&(q-1)==0)


def peeling_indices(q,bad,all_regular=False):
    regular = [t for t in range(q) if t not in bad]
    differences = {(a-b)%q for a in bad for b in bad}
    peel = [t for t in regular if all(u%q not in differences for u in (2*t+1,4*t+2,4*t+1))]
    if all_regular:
        peel = regular
    remaining = set(range(q))-set(peel)
    exceptional = sorted((a,b) for a in remaining for b in remaining if a in bad or b in bad)
    return regular,peel,exceptional


def require_prime_power(q):
    if q<64:
        raise ValueError("expected a prime-power side of at least 64")
    factor = next((p for p in range(2,isqrt(q)+1) if q%p==0),q)
    while q%factor==0:
        q //= factor
    if q!=1:
        raise ValueError("expected a prime-power side")


def power_indices(q):
    require_prime_power(q)
    return reference_indices(q)


def named_reference(graph,seed,exceptions,axis_edges=None):
    q = isqrt(len(graph))
    if q*q!=len(graph):
        raise ValueError("reference vertex count must be square")
    regular,peel,exceptional = reference_indices(q)
    if len(exceptions)!=len(exceptional):
        raise ValueError("the supplied tuple has the wrong exceptional cardinality")
    relation,_ = line_relation(graph,heavy=True)
    h_line = v_line = None
    if 1 not in regular:
        if axis_edges is None:
            raise ValueError("the nonregular seed axes need their edge-class representatives")
        h_line = rooted_line(graph,seed[0],axis_edges[0])
        v_line = rooted_line(graph,seed[2],axis_edges[1])
    h = order_seed_line(graph,relation,*seed[:2],q,steps=(2,3),line=h_line)
    v = order_seed_line(graph,relation,*seed[2:],q,steps=(2,3),line=v_line)
    if set(h)&set(v)!={h[1]} or v[1]!=h[1]:
        raise ValueError("the marked oriented lines must cross at index one")
    return name_intersections(graph,relation,h,v,regular,peel,1,exceptions,q-len(regular))


def named_power_reference(graph,seed,exceptions):
    require_prime_power(isqrt(len(graph)))
    return named_reference(graph,seed,exceptions)


def arbitrary_side_line_tuple(q,t):
    """Coordinate positions for a line certificate. The verifier receives their graph vertices."""
    a,b = 2*t%q,(2*t+1)%q
    if 0 in (a,b) or a==(-b)%q:
        return None
    return ([(i,(i+a)%q) for i in range(gcd(b,q))]
            + [(i,(i+b)%q) for i in range(gcd(a,q))])


def received_reference(geo):
    """The simple synchronization graph and the final clauses attached to its actual hub names."""
    neighbors = {v:n for v,n in geo.clean_neighbors.items() if geo.wire_at[v]==geo.reference}
    hubs,contacts,attached = {},defaultdict(set),defaultdict(list)
    for pairs in actual_hubs(neighbors):
        sites = {v for pair in pairs for v in pair}
        label = min(v for v in sites if len(neighbors[v])==48)
        hubs[label] = sites
        for v in sites:
            if len(neighbors[v])==96:
                contacts[v].add(label)
        seams = {geo.module_at[v] for v in sites if len(neighbors[v])==64}
        if seams:
            m, = seams
            attached[geo.gate_at[m]].append(label)
    graph = {u:set() for u in hubs}
    for ends in contacts.values():
        a,b = ends
        graph[a].add(b)
        graph[b].add(a)
    return graph,hubs,{g:attached[g] for g in geo.final_clauses}


def signed_profiles(final_clauses,attached,names):
    columns = defaultdict(list)
    for gate,row in final_clauses.items():
        label = tuple(sorted(names[h] for h in attached[gate]))
        if len(label)!=4:
            raise ValueError("expected four distinct reference occurrences at each final gate")
        for x in row:
            columns[abs(x)].append((label,int(x<0)))
    return Counter(tuple(sorted(c)) for c in columns.values())
