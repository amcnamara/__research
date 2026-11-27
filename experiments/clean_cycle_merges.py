"""Exact finite checks for merging cubic two-factor cycles and Fisher triangles."""

from collections import defaultdict
from itertools import combinations
from random import Random


def edge(a,b):
    return (a,b) if a<b else (b,a)


def adjacency(edges):
    result = defaultdict(list)
    for a,b in edges:
        result[a].append(b)
        result[b].append(a)
    return result


def components(vertices,edges):
    adj = adjacency(edges)
    left = set(vertices)
    parts = []
    while left:
        part = {left.pop()}
        stack = list(part)
        while stack:
            for w in adj[stack.pop()]:
                if w in left:
                    left.remove(w)
                    part.add(w)
                    stack.append(w)
        parts.append(part)
    return parts


class Instance:
    def __init__(self,cycles,matching):
        self.cycles = cycles
        self.factor = frozenset(edge(c[i-1],v) for c in cycles for i,v in enumerate(c))
        self.matching = frozenset(matching)
        self.component = {v:i for i,c in enumerate(cycles) for v in c}
        self.factor_neighbors = adjacency(self.factor)
        self.mate = {v:w for a,b in matching for v,w in ((a,b),(b,a))}
        assert all(len(c)>=3 for c in cycles) and not self.factor & self.matching
        assert len(self.mate) == 2*len(matching) == len(self.component)

    def physical_hamiltonian(self,changes):
        following = self.factor ^ changes
        assert all(len(adjacency(following)[v]) == 2 for v in self.component)
        return len(components(self.component,following)) == 1

    def mask_dp(self):
        certificate = {}
        for a,neighbors in self.factor_neighbors.items():
            root = self.component[a]
            for b in neighbors:
                initial = (1 << root,b)
                paths = {initial:frozenset([edge(a,b)])}
                queue = [initial]
                while queue:
                    mask,head = queue.pop()
                    changed = paths[mask,head]
                    w = self.mate[head]
                    if w == a:
                        if mask.bit_count() >= 2:
                            certificate[mask] = changed | {edge(head,a)}
                        continue
                    slot = self.component[w]
                    if slot <= root or mask >> slot & 1:
                        continue
                    for new_head in self.factor_neighbors[w]:
                        new = (mask | (1 << slot),new_head)
                        if new not in paths:
                            paths[new] = changed | {edge(head,w),edge(w,new_head)}
                            queue.append(new)
        return certificate

    def direct_cycles(self):
        # Enumerate alternating simple *physical* cycles, without component pruning.
        found = set()
        for start in self.component:
            def walk(v,seen,trace,matching_step):
                if matching_step:
                    next_sites = [self.mate[v]]
                else:
                    next_sites = self.factor_neighbors[v]
                for w in next_sites:
                    e = edge(v,w)
                    if w == start and matching_step and len(trace) >= 3:
                        found.add(frozenset([*trace,e]))
                    elif w > start and w not in seen:
                        walk(w,seen|{w},[*trace,e],not matching_step)
            walk(start,{start},[],False)
        return found

    def clean_mask(self,changed):
        slots = [self.component[a] for a,b in changed & self.factor]
        return sum(1 << i for i in slots) if len(set(slots)) == len(slots) else 0


def expand_base(base):
    adj = adjacency(base)
    cycles = []
    port = {}
    count = 0
    for v in sorted(adj):
        neighbors = sorted(adj[v])
        cycle = list(range(count,count+len(neighbors)))
        count += len(neighbors)
        cycles.append(cycle)
        port.update({(v,w):p for w,p in zip(neighbors,cycle)})
    matching = {edge(port[a,b],port[b,a]) for a,b in base}
    return Instance(cycles,matching),port


def span_from(root,masks):
    first = 1 << root
    reachable = {first:()}
    stack = [first]
    while stack:
        current = stack.pop()
        for m in masks:
            if (m & current).bit_count() != 1:
                continue
            following = current | m
            if following not in reachable:
                reachable[following] = (*reachable[current],m)
                stack.append(following)
    return reachable


def verify(instance):
    certificates = instance.mask_dp()
    brute = [(s,instance.clean_mask(s)) for s in instance.direct_cycles() if instance.clean_mask(s)]
    assert certificates.keys() == {m for _,m in brute}
    assert all((s,m) in brute for m,s in certificates.items())
    k = len(instance.cycles)
    masks = [m for _,m in brute]
    full = (1 << k)-1
    count = successful = hypertrees = 0
    obtainable = {1 << r for r in range(k)}
    for selection in range(1 << len(brute)):
        used = set()
        chosen = []
        for i,(changed,m) in enumerate(brute):
            if selection >> i & 1:
                if used & changed:
                    break
                used.update(changed)
                chosen.append(m)
        else:
            # For alternating cycles sharing a vertex is equivalent to sharing
            # its unique matching edge. Verify also before testing connectivity.
            assert len({v for e in used for v in e}) == len(used)
            count += 1
            ham = instance.physical_hamiltonian(used)
            successful += ham
            if not chosen:
                continue
            covered = 0
            for m in chosen:
                covered |= m
            nodes = [r for r in range(k) if covered >> r & 1]+list(range(k,k+len(chosen)))
            incidence = [(k+i,r) for i,m in enumerate(chosen) for r in range(k) if m >> r & 1]
            connected = len(components(nodes,incidence)) == 1
            if connected and len(incidence) == len(nodes)-1:
                obtainable.add(covered)
                assert ham == (covered==full)
                hypertrees += covered==full
    for r in range(k):
        reachable = span_from(r,certificates)
        assert set(reachable) == {m for m in obtainable if m >> r & 1}
        for m,sequence in reachable.items():
            physical = set()
            for s in sequence:
                assert not physical & certificates[s]
                physical.update(certificates[s])
            assert instance.physical_hamiltonian(physical) == (m==full)
    return len(masks),count,successful,hypertrees


def random_instances(rng):
    for lengths in ((3,3),(4,4),(3,3,4),(3,3,3,3),(4,4,4)):
        cycles = []
        n = 0
        for length in lengths:
            cycles.append(list(range(n,n+length)))
            n += length
        forbidden = {edge(c[i-1],v) for c in cycles for i,v in enumerate(c)}
        made = 0
        while made < 12:
            vertices = list(range(n))
            rng.shuffle(vertices)
            matching = {edge(a,b) for a,b in zip(vertices[::2],vertices[1::2])}
            if not matching & forbidden:
                yield Instance(cycles,matching)
                made += 1


def two_tetrahedra():
    base = set(combinations(range(4),2)) | set(combinations((0,4,5,6),2))
    g,_ = expand_base(base)
    masks = g.mask_dp()
    assert min(m.bit_count() for m in masks) >= 3 and 127 not in masks
    sequence = span_from(0,masks)[127]
    assert len(sequence) == 2 and all(m.bit_count()==4 for m in sequence)
    return g


def perfect_matchings(vertices,edges):
    adj = adjacency(edges)
    def choose(free):
        if not free:
            yield frozenset()
            return
        a = min(free)
        for b in adj[a]:
            if b in free:
                for rest in choose(free-{a,b}):
                    yield rest | {edge(a,b)}
    return set(choose(set(vertices)))


def fisher_control(base):
    g,port = expand_base(base)
    adj = adjacency(base)
    assert all(len(vs)==3 for vs in adj.values())
    all_edges = g.matching | g.factor
    pm = perfect_matchings(g.component,all_edges)
    even = []
    for m in range(1 << len(base)):
        edges = frozenset(e for i,e in enumerate(base) if m >> i & 1)
        if all(len(adjacency(edges)[v]) % 2 == 0 for v in adj):
            even.append(edges)
    external = {edge(port[a,b],port[b,a]):(a,b) for a,b in base}
    decoded = {}
    for matching in pm:
        subgraph = frozenset(e for physical,e in external.items() if physical not in matching)
        assert subgraph not in decoded
        decoded[subgraph] = matching
        ports = adjacency(subgraph)
        for v in adj:
            if ports[v]:
                a,b = ports[v]
                assert edge(port[v,a],port[v,b]) in matching
        active = {v for e in subgraph for v in e}
        cycle_count = len(components(active,subgraph)) + len(adj)-len(active)
        assert len(components(g.component,all_edges-matching)) == cycle_count
    assert decoded.keys() == set(even)
    assert len(pm) == 1 << (len(base)-len(adj)+len(components(adj,base)))
    single = 0
    for q,m in decoded.items():
        for r,p in decoded.items():
            changed = m ^ p
            difference = q ^ r
            projected = {external[e] for e in changed if e in external}
            assert projected == difference
            physical_parts = components({v for e in changed for v in e},changed)
            parts = components({v for e in difference for v in e},difference)
            assert len(physical_parts) == len(parts)
            for part in physical_parts:
                projected_component = {external[e] for e in changed & external.keys() if e[0] in part}
                assert projected_component and all(len(ns)==2 for ns in adjacency(projected_component).values())
                assert len(components({v for e in projected_component for v in e},projected_component)) == 1
            single += len(parts)==1
    return len(pm),len(pm)**2,single


def iterated_fisher_control(base):
    first,_ = expand_base(base)
    second,_ = expand_base(first.factor | first.matching)
    edges = second.factor | second.matching
    matchings = perfect_matchings(second.component,edges)
    successes = sum(len(components(second.component,edges-m))==1 for m in matchings)
    n = len(adjacency(base))
    beta = len(base)-n+1
    old_hamilton = sum(
        all(len(ns)==2 for ns in adjacency(q).values()) and len(components(range(n),q))==1
        for q in combinations(base,n))
    assert successes == old_hamilton and successes > 0
    assert len(matchings) == 1 << (beta+n)
    assert successes*(1 << n) <= len(matchings)
    return successes,len(matchings)


if __name__ == "__main__":
    rng = Random(73)
    instances = [*random_instances(rng),two_tetrahedra()]
    stats = list(map(verify,instances))
    switches,sets,ham,trees = map(sum,zip(*stats))
    print(f"{len(stats)} two-factors, {switches} clean physical exchanges, {sets} disjoint switch sets; "
          f"{ham} Hamiltonian and {trees} spanning incidence trees.")
    print("Joined tetrahedral blocks require two four-component exchanges; no two-component exchange exists.")
    k4 = sorted(combinations(range(4),2))
    prism = sorted({edge(i,(i+1)%3) for i in range(3)} | {edge(i+3,(i+1)%3+3) for i in range(3)}
                   | {(i,i+3) for i in range(3)})
    cube = [(v,v ^ (1 << i)) for v in range(8) for i in range(3) if not (v >> i & 1)]
    data = [fisher_control(base) for base in (k4,prism,cube)]
    print(f"Fisher matching counts {[r[0] for r in data]}, {sum(r[1] for r in data)} ordered pairs, "
          f"{sum(r[2] for r in data)} single alternating-cycle projections.")
    print(f"Double Fisher Hamiltonian-complement counts (hits, all): "
          f"{[iterated_fisher_control(base) for base in (k4,prism)]}.")
