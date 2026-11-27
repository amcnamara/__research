"""Exact prism-gadget, loop-charge and small-cut controls."""

from collections import Counter
from itertools import combinations


def edge(u,v):
    return (u,v) if u<v else (v,u)


def neighbors(vertices,edges):
    result = {v:[] for v in vertices}
    for u,v in edges:
        result[u].append(v)
        result[v].append(u)
    return result


def components(vertices,edges):
    adj = neighbors(vertices,edges)
    free = set(adj)
    parts = []
    while free:
        part = {free.pop()}
        queue = list(part)
        while queue:
            for v in adj[queue.pop()]:
                if v in free:
                    free.remove(v)
                    queue.append(v)
                    part.add(v)
        parts.append(part)
    return parts


def covers(vertices,edges,endpoints=()):
    """Enumerate raw degree-constrained edge subsets through their complements."""
    adj = neighbors(vertices,edges)
    degree = {v:1 if v in endpoints else 2 for v in vertices}
    free = {v for v in vertices if len(adj[v])==degree[v]+1}
    assert all(len(adj[v])-degree[v] in (0,1) for v in vertices)
    sites = set(vertices)
    def match(remaining,omitted):
        if not remaining:
            yield edges-omitted
            return
        u = min(remaining,key=lambda v:sum(w in remaining for w in adj[v]))
        for v in adj[u]:
            if v in remaining:
                yield from match(remaining-{u,v},omitted|{edge(u,v)})
    assert free <= sites
    yield from match(free,set())


def pole():
    prism = {edge(j*5+i,j*5+(i+1)%5) for j in range(2) for i in range(5)}
    prism |= {(i,5+i) for i in range(5)}
    return set(range(1,10)),{e for e in prism if 0 not in e}


def pole_signature():
    sites,edges = pole()
    adj = neighbors(sites,edges)
    signatures = {}
    for s,t in combinations((1,4,5),2):
        def paths(u,seen):
            if u == t:
                return int(seen==sites)
            return sum(paths(v,seen|{v}) for v in adj[u] if v not in seen)
        signatures[s,t] = paths(s,{s})
    assert signatures == {(1,4):3,(1,5):1,(4,5):1}
    return signatures


def pole_polynomials():
    sites,edges = pole()
    results = []
    for ends in ((),(1,4),(1,5),(4,5)):
        counts = Counter(len(components(sites,word))-int(bool(ends)) for word in covers(sites,edges,ends))
        results.append([counts[j] for j in range(max(counts)+1)])
    assert results == [[0,1],[3,2],[1,2],[1,2]]
    return results


def ladder(r,expanded=False):
    s,t = 2*r,2*r+1
    rails = [[s,*[2*i+j for i in range(r)],t] for j in range(2)]
    if not expanded:
        edges = {edge(a,b) for rail in rails for a,b in zip(rail,rail[1:])}
        edges |= {(2*i,2*i+1) for i in range(r)}
        return set(range(2*r+2)),edges,s,t
    _,body = pole()
    snew,tnew = 18*r,18*r+1
    def port(v,k):
        return 9*v+k-1
    edges = {edge(port(v,a),port(v,b)) for v in range(2*r) for a,b in body}
    for rail in rails:
        for a,b in zip(rail,rail[1:]):
            left = snew if a==s else port(a,1)
            right = tnew if b==t else port(b,4)
            edges.add(edge(left,right))
    edges |= {edge(port(2*i,5),port(2*i+1,5)) for i in range(r)}
    return set(range(18*r+2)),edges,snew,tnew


def splice(r,expanded):
    sites,edges,s,t = ladder(r,expanded)
    p,q,u,v,a,b = range(len(sites),len(sites)+6)
    old = set(combinations((u,v,a,b),2))-{(u,v)}
    edges |= old | {edge(p,q),edge(p,s),edge(q,t),edge(u,p),edge(v,q)}
    return sites|{p,q,u,v,a,b},edges


def signatures_control(signatures):
    # Count subgraphs on the bare ladders, weighting every physically chosen
    # local port pair by its independently enumerated pole signature.
    counts = []
    for r in range(1,9):
        sites,edges,s,t = ladder(r)
        total = []
        for ends in ((s,t),()):
            weighted = bases = 0
            for selected in covers(sites,edges,ends):
                if len(components(sites,selected)) != 1:
                    continue
                bases += 1
                adj = neighbors(sites,selected)
                ways = 1
                for v in range(2*r):
                    ports = []
                    for w in adj[v]:
                        if w == (v ^ 1):
                            ports.append(5)
                        else:
                            ports.append(4 if w == s or (w != t and w<v) else 1)
                    ways *= signatures[tuple(sorted(ports))]
                weighted += ways
            assert bases == (2 if ends else 1)
            total.append(weighted)
        assert total == [2,9**r]
        counts.append(tuple(total))
    return counts


def raw_graph_control():
    measured = []
    for r in (1,2):
        sites,edges,s,t = ladder(r,True)
        paths = sum(len(components(sites,f))==1 for f in covers(sites,edges,(s,t)))
        cycles = sum(len(components(sites,f))==1 for f in covers(sites,edges))
        assert (paths,cycles) == (2,9**r)
        joined,graph = splice(r,True)
        histogram = Counter(len(components(joined,f)) for f in covers(joined,graph))
        assert histogram[1] == 4 and histogram[2] >= 2*9**r
        measured.append((len(joined),histogram[1],histogram[2],sum(histogram.values())))
    return measured


def edge_boundary(edges):
    mask = 0
    for u,v in edges:
        mask ^= (1 << u) ^ (1 << v)
    return mask


def charges_control():
    sites,edges = splice(1,False)
    even = [eta for eta in range(1 << len(sites)) if eta.bit_count()%2==0]
    types = Counter()
    compatible_pairs = total_pairs = 0
    for cover in covers(sites,edges):
        parts = components(sites,cover)
        c = len(parts)
        masks = [sum(1 << v for v in part) for part in parts]
        witness = Counter({0:1})
        for e in cover:
            step = edge_boundary([e])
            combined = witness.copy()
            combined.update({x ^ step:n for x,n in witness.items()})
            witness = combined
        compatible = 0
        for eta in even:
            hit = all((eta & m).bit_count()%2==0 for m in masks)
            assert witness[eta] == (1 << c)*hit
            compatible += hit
        assert compatible*(1 << (c-1)) == len(even)
        assert sum(witness.values()) == 2*len(even)
        types[c] += 1
        compatible_pairs += compatible
        total_pairs += len(even)
    assert len(types)>1
    return types,compatible_pairs,total_pairs


def multiply(a,b):
    # F_16 = F_2[t]/(t^4+t+1).
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 0b10011
        b >>= 1
    return result


def vandermonde_control(d):
    sites,edges = splice(1,False)
    adj = neighbors(sites,edges)
    queue = [0]
    seen = {0}
    tree = []
    while queue:
        v = queue.pop()
        for w in sorted(adj[v]):
            if w not in seen:
                seen.add(w)
                tree.append(edge(v,w))
                queue.append(w)
    assert seen == sites and len(tree)==len(sites)-1 <= 16
    labels = [0]*len(sites)
    edge_labels = []
    for x,(a,b) in enumerate(tree):
        power = 1
        val = 0
        for j in range(d):
            val |= power << (4*j)
            power = multiply(power,x)
        labels[a] ^= val
        labels[b] ^= val
        edge_labels.append(val)
    def xor(values):
        result = 0
        for v in values:
            result ^= v
        return result
    assert xor(labels)==0
    small = missed = 0
    for cut in range(1,(1 << len(sites))-1):
        crossing = [i for i,(u,v) in enumerate(tree) if (cut >> u ^ cut >> v) & 1]
        charge = xor(labels[i] for i in sites if cut >> i & 1)
        assert charge == xor(edge_labels[i] for i in crossing)
        if len(crossing)<=d:
            assert charge
            small += 1
        if charge==0:
            missed += 1
    passed = rejected = 0
    for cover in covers(sites,edges):
        parts = components(sites,cover)
        neutral = all(not xor(labels[v] for v in part) for part in parts)
        boundaries = [sum((a in part)!=(b in part) for a,b in tree) for part in parts]
        if len(parts)>1 and min(boundaries)<=d:
            assert not neutral
        if len(parts)==1:
            assert neutral
        passed += neutral
        rejected += not neutral
    assert rejected and missed
    return small,missed,passed,rejected


def charge_bypass(modules):
    old_sites = set(range(4))
    old_edges = set(combinations(range(4),2))
    marks = {edge(u,v) for u,v,_,_ in modules}
    edges = old_edges-marks
    sites = old_sites.copy()
    charge = 0
    pins = []
    local_product = Counter({0:1})
    for u,v,r,expanded in modules:
        inner,local,s0,t0 = ladder(r,expanded)
        shift = max(sites)+1
        s,t = shift+s0,shift+t0
        p,q = shift+len(inner),shift+len(inner)+1
        sites |= {shift+j for j in inner}|{p,q}
        edges |= {edge(shift+a,shift+b) for a,b in local}
        edges |= {edge(u,p),edge(p,s),edge(p,q),edge(q,t),edge(q,v)}
        pins.append((edge(u,p),edge(p,s)))
        charge ^= (1 << u) ^ (1 << s)
        # Independent fiber calculation on the stand-alone ladder with degree
        # one at s and t. It has one open path and possibly additional cycles.
        polynomial = Counter(len(components(inner,word))-1 for word in covers(inner,local,(s0,t0)))
        multiplied = Counter()
        for i,a in local_product.items():
            for j,b in polynomial.items():
                multiplied[i+j] += a*b
        local_product = multiplied
    old_factors = {frozenset(word) for word in covers(old_sites,old_edges) if marks <= word}
    fibers = {word:Counter() for word in old_factors}
    total = hits = 0
    for word in covers(sites,edges):
        parts = components(sites,word)
        neutral = all(sum((charge >> i) & 1 for i in part)%2==0 for part in parts)
        all_pins = all(first in word and second in word for first,second in pins)
        assert neutral == all_pins
        if neutral:
            image = frozenset((word & old_edges)|marks)
            assert image in old_factors
            extra = len(parts)-len(components(old_sites,image))
            assert extra >= 0
            fibers[image][extra] += 1
            hits += 1
        total += 1
    assert len(fibers)==2 and all(poly==local_product for poly in fibers.values())
    return len(sites),total,hits,[local_product[j] for j in range(max(local_product)+1)]


def marked_triangles(base):
    old = {v for e in base for v in e}
    adj = neighbors(old,base)
    assert all(len(ns)==3 for ns in adj.values())
    vertices,edges = set(),set()
    port = {}
    charge = set()
    for u in sorted(old):
        ps = list(range(len(vertices),len(vertices)+3))
        vertices.update(ps)
        edges.update(combinations(ps,2))
        charge.add(ps[(u+1)%3])
        for v,p in zip(sorted(adj[u]),ps):
            port[u,v] = p
    external = {edge(port[u,v],port[v,u]):(u,v) for u,v in base}
    edges.update(external)
    neutral = {}
    for word in covers(vertices,edges):
        parts = components(vertices,word)
        if all(len(charge & p)%2==0 for p in parts):
            projected = frozenset(external[e] for e in word if e in external)
            assert projected not in neutral
            neutral[projected] = len(parts)
    even = {}
    matchings = []
    for word in covers(old,base):
        matchings.append(base-word)
        parts = components(old,word)
        if all(len(p)%2==0 for p in parts):
            even[frozenset(word)] = len(parts)
    assert neutral == even
    # Ordered disjoint perfect matchings specify the first and second colors.
    colorings = sum(first.isdisjoint(second) for first in matchings for second in matchings)
    assert colorings == sum(2**cycles for cycles in even.values())
    return sorted(Counter(neutral.values()).items()),colorings


def edge_sign_control():
    edges = list(combinations(range(4),2))
    cycles = []
    for chosen in range(1,1 << len(edges)):
        word = [e for j,e in enumerate(edges) if chosen >> j & 1]
        used = {v for e in word for v in e}
        if len(components(used,word))==1 and all(len(ns)==2 for ns in neighbors(used,word).values()):
            cycles.append((chosen,sum(1 << v for v in used)))
    assert len(cycles)==7
    hits = Counter()
    comparisons = 0
    for eta in range(16):
        if eta.bit_count()%2:
            continue
        for signs in range(64):
            matches = [(eta & vertices).bit_count()%2 == (signs & support).bit_count()%2
                       for support,vertices in cycles]
            hits[eta] += all(matches)
            comparisons += len(matches)
    assert {eta for eta,n in hits.items() if n} == {0,15}
    assert hits[0] == hits[15] == 8
    return comparisons,dict(sorted(hits.items()))


if __name__ == "__main__":
    signature = pole_signature()
    print(f"Prism port counts {signature}; composed ladder (paths, cycles) {signatures_control(signature)}.")
    print(f"Pole loop coefficients (unused, rim pair, two spoke pairs): {pole_polynomials()}.")
    print(f"Raw splice counts (vertices, Hamilton, two loops, all covers): {raw_graph_control()}.")
    types,accepted,pairs = charges_control()
    print(f"Loop histogram {sorted(types.items())}; {accepted}/{pairs} compatible cover/charge pairs.")
    print(f"Vandermonde (small cuts, neutral cuts, passed covers, rejected covers): "
          f"{[vandermonde_control(d) for d in (2,3)]}.")
    for shell in ([(0,1,1,True)],[(0,1,2,True)],[(0,1,1,False),(2,3,2,False)],
                  [(0,1,1,True),(2,3,2,False)]):
        bypass = charge_bypass(shell)
        if len(shell)==1:
            coeffs = [2]
            for _ in range(shell[0][2]):
                for slope in (1,6):
                    coeffs = [a+b for a,b in zip([*coeffs,0],[0,*[slope*x for x in coeffs]])]
            assert bypass[-1] == coeffs
        print(f"Charge bypass (vertices, covers, neutral, coefficients per old factor): {bypass}.")
    k4 = set(combinations(range(4),2))
    prism = {edge(i,(i+1)%3) for i in range(3)} | {edge(3+i,3+(i+1)%3) for i in range(3)}
    prism |= {(i,3+i) for i in range(3)}
    cube = {(v,v ^ (1 << i)) for v in range(8) for i in range(3) if not (v >> i & 1)}
    print(f"Marked Fisher triangles (histogram by cycle count, labeled edge colorings): "
          f"{[marked_triangles(base) for base in (k4,prism,cube)]}.")
    print(f"K4 vertex/edge-sign identity (cycle comparisons, signs per even charge): {edge_sign_control()}.")
