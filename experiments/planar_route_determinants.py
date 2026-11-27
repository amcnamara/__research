"""Exact finite Fisher matchings, rooted-arrow completion and route costs."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import prod

from spanning_tree_clause_selection import ladder, minor, tree_distances


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        adj[a].append((b, i))
        adj[b].append((a, i))
    return adj


def fisher_matchings(n, edges, s, t, activity):
    """Enumerate the decorated graph itself; each external dimer is labeled."""
    augmented = edges + [(s, t)]
    cities = [[] for _ in range(n)]
    decorated = defaultdict(list)

    def connect(a, b, weight, label):
        decorated[a].append((b, weight, label))
        decorated[b].append((a, weight, label))

    degrees = [len(l) for l in adjacency(n, edges)]
    for i, (a, b) in enumerate(augmented):
        cities[a].append(2*i)
        cities[b].append(2*i+1)
        if i < len(edges):
            connect(2*i, 2*i+1, 1/activity, i)
    for v, ports in enumerate(cities):
        assert len(ports) <= 3
        for a, b in combinations(ports, 2):
            connect(a, b, Q(1, degrees[v]), None)

    def enumerate_dimers(remaining, external, weight):
        if not remaining:
            yield external, weight
            return
        first = (remaining & -remaining).bit_length() - 1
        for second, w, label in decorated[first]:
            if remaining >> second & 1:
                next_edges = external if label is None else external | (1 << label)
                yield from enumerate_dimers(remaining ^ (1 << first) ^ (1 << second),
                                            next_edges, weight*w)

    matching = {}
    all_edges = (1 << len(augmented))-1
    for external, w in enumerate_dimers((1 << (2*len(augmented)))-1, 0, Q(1)):
        covered = all_edges ^ external
        assert covered not in matching
        matching[covered] = w * activity**len(edges) * prod(degrees)
    return matching


def cycle_space(n, edges, s, t):
    """All even covers through the mark, as translates of the base cycle space."""
    adj = adjacency(n, edges)
    paths = {s: 0}
    order = [s]
    tree = set()
    for a in order:
        for b, i in adj[a]:
            if b not in paths:
                paths[b] = paths[a] ^ (1 << i)
                tree.add(i)
                order.append(b)
    covers = [(1 << len(edges)) | paths[t]]
    for i, (a, b) in enumerate(edges):
        if i not in tree:
            cycle = paths[a] ^ paths[b] ^ (1 << i)
            covers.extend([c ^ cycle for c in covers])
    assert len(covers) == 1 << (len(edges)-n+1)
    return covers


def route(n, edges, s, t, mask):
    used = [e for i, e in enumerate(edges) if mask >> i & 1]
    adj = adjacency(n, used)
    previous, current = None, s
    path = [s]
    while current != t:
        choices = [v for v, _ in adj[current] if v != previous]
        assert len(choices) == 1
        previous, current = current, choices[0]
        assert current not in path
        path.append(current)
    covered = {v for e in used for v in e}
    return path, covered


def arrow_completions(n, edges, roots, path_mask):
    adj = adjacency(n, edges)
    outside = set(range(n)) - set(roots)
    sites = sorted(outside)
    forest = set()
    for choices in product(*(adj[v] for v in sites)):
        parents = {v: u for v, (u, i) in zip(sites, choices)}
        reached = set(roots)
        for start in sites:
            seen = set()
            v = start
            while v not in reached and v not in seen:
                seen.add(v)
                v = parents[v]
            if v not in reached:
                break
            reached.update(seen)
        else:
            mask = path_mask | sum(1 << i for _, i in choices)
            assert mask not in forest
            forest.add(mask)
    return forest


def full_matching_count(n, edges, s, t):
    aug = edges + [(s, t)]
    adj = adjacency(n, aug)
    if min(map(len, adj)) < 2:
        return 0
    vertices = {v for v in range(n) if len(adj[v]) == 3}

    def count(remaining):
        if not remaining:
            return 1
        v = min(remaining)
        return sum(count(remaining-{u, v}) for u, i in adj[v]
                   if u in remaining and i < len(edges))

    return count(vertices)


def exact_kernel(n, edges, t, activity):
    s = 0
    activity = Q(activity)
    covers = cycle_space(n, edges, s, t)
    match = fisher_matchings(n, edges, s, t, activity)
    assert set(covers) == match.keys()
    degrees = [len(a) for a in adjacency(n, edges)]
    target = tree_distances(n, edges, t)
    accepted = Counter()
    full = clean = 0
    for mask in covers:
        path, touched = route(n, edges, s, t, mask)
        outside = set(range(n))-touched
        w = activity**(mask.bit_count()-1) * prod(degrees[v] for v in outside)
        assert w == match[mask]
        full += len(touched) == n
        if touched != set(path):
            continue
        clean += len(path) == n
        initial = mask ^ (1 << len(edges))
        completions = arrow_completions(n, edges, path, initial)
        assert len(completions) == minor(n, Counter(edges), path)
        for tree in completions:
            accepted[tree] += w / prod(degrees[v] for v in outside)
    assert full == full_matching_count(n, edges, s, t)
    assert accepted == {tree: activity**d for tree, d in target.items()}
    assert clean == sum(d == n-1 for d in target.values())
    return len(match), len(accepted), clean, full, sum(accepted.values()) / sum(match.values())


def modules(b):
    edges = []
    for j in range(b):
        v = 6*j
        edges.extend((a+v, c+v) for a, c in
                     ((0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (2, 5)))
        if j:
            edges.append((v-5, v))
    return 6*b, edges, 6*b-5


def path_polynomial(b, activity):
    return activity**(b-1) * (11*activity+3*activity**3+activity**5)**b


def serial_control(b):
    n, edges, t = modules(b)
    covers = cycle_space(n, edges, 0, t)
    assert full_matching_count(n, edges, 0, t) == 2**b
    full = [route(n, edges, 0, t, c) for c in covers]
    assert sum(len(p) == n for p, _ in full) == 1
    for activity in (Q(1, 2), Q(2), Q(128)):
        # Local occupation weights may have arbitrarily different site prices.
        vertex = [Q(2+(v%3), 1+(v%2)) for v in range(n)]
        weights = [activity**(c.bit_count()-1)*prod(vertex[v] for v in touched)
                   for c, (p, touched) in zip(covers, full)]
        hamilton = sum(w for w, (p, _) in zip(weights, full) if len(p) == n)
        assert hamilton/sum(weights) <= Q(1, 2**b)
    if b <= 2:
        trees = tree_distances(n, edges, t)
        for activity in (Q(1, 3), Q(7)):
            assert sum(activity**d for d in trees.values()) == path_polynomial(b, activity)
    activity = 2**(len(edges)+8)
    degrees = [len(row) for row in adjacency(n, edges)]
    w_all = sum(activity**(c.bit_count()-1)*prod(degrees[v] for v in range(n) if v not in used)
                for c, (_, used) in zip(covers, full))
    rate = Q(path_polynomial(b, activity), w_all)
    assert abs(rate*2**b - 1) < Q(1, 100)
    return rate



def switch_modules(b):
    # First interchange names 0 and 1 to make the first open terminal vertex zero.
    rename = lambda u: 1 if u == 0 else 0 if u == 1 else u
    local = [(0,1), (2,3), (4,5), (6,7), (1,4), (0,5), (3,6), (2,7),
             (3,8), (8,4), (5,9), (9,6), (7,10), (10,0)]
    edges = []
    pairs = []
    for j in range(b):
        at = len(edges)
        pairs.append((at, at+1))
        edges.extend((rename(u)+11*j, rename(v)+11*j) for u, v in local)
        if j:
            edges.append((11*(j-1)+2, 11*j))
    return 11*b, edges, 11*(b-1)+2, pairs


def paired_switch_control():
    n, edges, t, _ = switch_modules(1)
    histogram = Counter(tree_distances(n, edges, t).values())
    assert histogram == {4: 192, 6: 182, 8: 8, 10: 2}
    for b in (1, 2, 3):
        n, edges, t, pairs = switch_modules(b)
        covers = cycle_space(n, edges, 0, t)
        full = {}
        for c in covers:
            path, used = route(n, edges, 0, t, c)
            if len(used) == n:
                switches = tuple(c >> i & 1 for pair in pairs for i in pair)
                is_clean = all(a == d for a, d in zip(switches[::2], switches[1::2]))
                assert (len(path) == n) == is_clean
                assert switches not in full
                full[switches] = c
        assert len(full) == 4**b == full_matching_count(n, edges, 0, t)
        aug = edges + [(0, t)]
        adj = adjacency(n, aug)
        # Assign a price to each absent external edge and a separate one to
        # every occupied local pair. These are arbitrary positive Fisher weights.
        weights = {}
        for switches, c in full.items():
            weight = prod(1+i%5 for i in range(len(edges)) if not (c >> i & 1))
            for v, lits in enumerate(adj):
                occupied = sorted(i for _, i in lits if c >> i & 1)
                assert len(occupied) == 2
                a, d = occupied
                weight *= 1 + (3*a+d+v) % 7
            weights[switches] = weight
        total = sum(weights.values())
        bias = [Q(sum(w for s, w in weights.items() if s[i]), total) for i in range(2*b)]
        for s, w in weights.items():
            assert Q(w, total) == prod(p if bit else 1-p for bit, p in zip(s, bias))
        clean_mass = [Q(w, total) for s, w in weights.items()
                      if all(a == d for a, d in zip(s[::2], s[1::2]))]
        assert min(clean_mass) <= Q(1, 4**b)
        overlap = sum(min(x, Q(1, 2**b)) for x in clean_mass)
        assert overlap**2 <= Q(1, 2**b)
    # M=4 components on six blocks attain the sector-overlap bound in the
    # packed limit: first two labels mixed fairly, next two fixed, last two
    # have independent fair square choices.
    b, a = 6, 2
    half = (b-a)//2
    overlap = Q(0)
    for labels in product((0, 1), repeat=b):
        q = Q(0) if any(labels[a:a+half]) else Q(1, 2**a * 4**half)
        overlap += min(q, Q(1, 2**b))
    assert overlap**2 == Q(2**a, 2**b)
    return histogram, overlap



def component_count(n, edges):
    parent = list(range(n))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for a, b in edges:
        parent[root(a)] = root(b)
    return len({root(i) for i in range(n)})



def paired_ports(cycle, shift):
    n = len(cycle)
    return [(cycle[(i+shift) % n], cycle[(i+shift+1) % n]) for i in range(0, n, 2)]


def pieces(ports, links):
    adj = {v: [] for v in ports}
    for a, b in links:
        adj[a].append(b)
        adj[b].append(a)
    remaining = set(ports)
    result = []
    while remaining:
        group = [remaining.pop()]
        for v in group:
            for u in adj[v]:
                if u in remaining:
                    remaining.remove(u)
                    group.append(u)
        result.append(group)
    return result


def spliced_count(polygons, links, exceptional_bits):
    # Smooth the large disks, then recover the face coloring of the actual
    # spliced four-valent rotation system and evaluate its Tait tree minor.
    squares = [c for c in polygons if len(c) == 4]
    large = [c for c in polygons if len(c) != 4]
    fixed = [e for c, bit in zip(large, exceptional_bits) for e in paired_ports(c, bit)]
    ports = set(sum((list(c) for c in polygons), []))
    square_ports = {v for c in squares for v in c}
    new_links = []
    closed = 0
    for group in pieces(ports, links+fixed):
        ends = sorted(square_ports.intersection(group))
        if ends:
            assert len(ends) == 2
            new_links.append(tuple(ends))
        else:
            closed += 1
    if closed or not squares:
        return int(closed == 1 and not squares)
    order = {v: c[(i+1) % 4] for c in squares for i, v in enumerate(c)}
    if len(pieces(square_ports, new_links+list(order.items()))) != 1:
        return 0
    mate = {v: u for a, b in new_links for v, u in ((a, b), (b, a))}
    # Following an edge then taking the next port traces a face.
    face = {}
    num_faces = 0
    for port in sorted(square_ports):
        if port in face:
            continue
        v = port
        while v not in face:
            face[v] = num_faces
            v = order[mate[v]]
        assert v == port
        num_faces += 1
    neighbors = [[] for _ in range(num_faces)]
    for a, b in new_links:
        neighbors[face[a]].append(face[b])
        neighbors[face[b]].append(face[a])
    color = {0: 0}
    queue = [0]
    for f in queue:
        for g in neighbors[f]:
            if g not in color:
                color[g] = color[f] ^ 1
                queue.append(g)
            assert color[f] != color[g]
    black = {f: i for i, f in enumerate(f for f in color if not color[f])}
    tait = Counter()
    for c in squares:
        ends = [black[face[u]] for u in c if face[u] in black]
        assert len(ends) == 2
        if ends[0] != ends[1]:
            tait[tuple(sorted(ends))] += 1
    return minor(len(black), tait, (0,))


def polygon_control(square_cycles, raw_links):
    # Merge adjacent square disks along one of their connector intervals. This
    # is a single hexagonal switch on a planar drawing with four other squares.
    links = raw_links[:]
    a, b = links.pop(0)
    left = next(c for c in square_cycles if a in c)
    right = next(c for c in square_cycles if b in c)
    assert left != right

    def after(c, v):
        i = c.index(v)
        return c[i+1:] + c[:i]

    merged = after(left, a) + after(right, b)
    polygons = [merged] + [c for c in square_cycles if c not in (left, right)]
    # The second map has no square left. Two hexagons with parallel links have
    # three separate loops in two states and one loop in the other two.
    two_hex = [list(range(6)), list(reversed(range(6, 12)))]
    parallel = [(i, i+6) for i in range(6)]
    # A disconnected remaining square, or a preclosed strand alongside a square,
    # must never be counted as a one-circuit completion.
    single_square = [list(range(12, 16))]
    square_links = [(12, 13), (14, 15)]
    examples = [(polygons, links), (two_hex, parallel),
                (two_hex+single_square, parallel+square_links),
                (single_square+[list(range(16, 20))], square_links+[(16,17),(18,19)])]
    outcomes = []
    for disks, connectors in examples:
        large = [c for c in disks if len(c) != 4]
        small = [c for c in disks if len(c) == 4]
        ports = set(sum(disks, []))
        counts = []
        for settings in product((0, 1), repeat=len(large)):
            fixed = [e for c, bit in zip(large, settings) for e in paired_ports(c, bit)]
            brute = 0
            for bits in product((0, 1), repeat=len(small)):
                transitions = fixed + [e for c, bit in zip(small, bits)
                                       for e in paired_ports(c, bit)]
                brute += len(pieces(ports, connectors+transitions)) == 1
            assert spliced_count(disks, connectors, settings) == brute
            counts.append(brute)
        outcomes.append(counts)
    assert sorted(outcomes[1]) == [0, 0, 1, 1]
    assert all(not x for counts in outcomes[2:] for x in counts)
    return outcomes[0]

def medial_control():
    # Four black faces with the clockwise orders of a plane K4 embedding.
    rotations = [[1, 3, 2], [2, 3, 0], [0, 3, 1], [0, 1, 2]]
    base = list(combinations(range(4), 2))
    edge_id = {edge: i for i, edge in enumerate(base)}
    weights = {edge: i+2 for i, edge in enumerate(base)}
    all_physical = []
    locals_ = []
    for i in range(len(base)):
        ports = [4*i+j for j in range(4)]
        sides = [(ports[j], ports[(j+1) % 4]) for j in range(4)]
        all_physical.extend(sides)
        locals_.append((sides[::2], sides[1::2]))
    total_ports = 4*len(base)
    connectors = []
    n = total_ports
    for v, order in enumerate(rotations):
        port_pairs = []
        for u in order:
            e = tuple(sorted((u, v)))
            start = 4*edge_id[e]+2*int(v != e[0])
            port_pairs.append((start, start+1))
        for i, (_, outgoing) in enumerate(port_pairs):
            incoming = port_pairs[(i+1) % len(port_pairs)][0]
            connectors.extend([(outgoing, n), (n, incoming)])
            n += 1
    all_physical += connectors
    mark = connectors[0]
    open_edges = all_physical[:]
    open_edges.remove(mark)
    edge_pos = {edge: i for i, edge in enumerate(open_edges)}
    clean_weight = 0
    clean_count = 0
    lifted_omissions = 0
    for state in range(1 << len(base)):
        selected = [e for i, e in enumerate(base) if state >> i & 1]
        local = [pair for i, choices in enumerate(locals_) for pair in choices[state >> i & 1]]
        cover = connectors + local
        circuits = component_count(n, cover)
        c = component_count(len(rotations), selected)
        assert circuits == 2*c-len(rotations)+len(selected)
        assert (circuits == 1) == (c == 1 and len(selected) == len(rotations)-1)
        if circuits == 1:
            clean_count += 1
            clean_weight += prod(weights[e] for e in selected)
            path = cover[:]
            path.remove(mark)
            adj = adjacency(n, path)
            assert len(path) == n-1 and component_count(n, path) == 1
            assert {i for i, row in enumerate(adj) if len(row) == 1} == set(mark)
            # Restore a distinct omission in each excluded base edge after L=2.
            present = {edge_pos[e] for e in path}
            missing = sorted(set(range(len(open_edges))) - present)
            length = 2
            forbidden_masks = {sum(1 << (length*e+j) for e, j in zip(missing, choices))
                               for choices in product(range(length), repeat=len(missing))}
            assert len(forbidden_masks) == length**(len(open_edges)-n+1)
            for mask in forbidden_masks:
                restored = {e for e in range(len(open_edges))
                            if all(not (mask >> (length*e+k) & 1) for k in range(length))}
                assert restored == present
            lifted_omissions += len(forbidden_masks)
    assert clean_count == minor(len(rotations), Counter(base), (0,)) == 16
    assert clean_weight == minor(len(rotations), weights, (0,))
    cases = polygon_control([list(range(4*i, 4*i+4)) for i in range(len(base))],
                            [(connectors[j][0], connectors[j+1][1])
                             for j in range(0, len(connectors), 2)])
    return n, clean_count, clean_weight, lifted_omissions, cases



def split_oracle(n, edges, groups):
    """Return raw pinned determinant weights and raw joint split weights."""
    @lru_cache(None)
    def weight(inside=0, outside=0):
        if inside & outside:
            return 0
        parent = list(range(n))

        def root(i):
            while i != parent[i]:
                i = parent[i]
            return i

        preweight = 1
        for i, (u, v, w) in enumerate(edges):
            if inside >> i & 1:
                a, b = root(u), root(v)
                if a == b:
                    return 0
                parent[a] = b
                preweight *= w
        labels = {v: i for i, v in enumerate(sorted({root(v) for v in range(n)}))}
        residual = Counter()
        for i, (u, v, w) in enumerate(edges):
            a, b = labels[root(u)], labels[root(v)]
            if a != b and not ((inside | outside) >> i & 1):
                residual[min(a,b), max(a,b)] += w
        return preweight * minor(len(labels), residual, (0,))

    mask = [sum(1 << i for i in group) for group in groups]

    def joint(selected, inside=0, outside=0):
        total = 0
        for states in product((-1, 0, 1), repeat=len(selected)):
            a, b, sign = inside, outside, 1
            for i, state in zip(selected, states):
                if state == 1:
                    a |= mask[i]
                    sign *= -1
                if state == 0:
                    b |= mask[i]
                    sign *= -1
            total += sign * weight(a, b)
        return total
    return weight, joint


def correlation_bound(k):
    n, edges, groups = 2*k+1, [], []
    for i in range(k):
        j = 4*i
        groups.extend(((j, j+2), (j+1, j+3)))
        for v in (2*i, 2*i+1):
            edges.extend(((v, v+1, 1), (v, v+1, 1 if k == 1 else 3*k-1)))
    weight, joint = split_oracle(n, edges, groups)
    pairs = sorted(combinations(range(len(groups)), 2), key=joint, reverse=True)
    forest = []
    for edge in pairs:
        if component_count(len(groups), forest+[edge]) < len(groups)-len(forest):
            forest.append(edge)

    def certificate(a=0, b=0):
        total = weight(a,b)
        if not total:
            return None
        return 1-Q(sum(joint((i,), a,b) for i in range(len(groups)))
                   - sum(joint(pair, a,b) for pair in forest), total)

    d = certificate()
    if k == 1:
        assert d == Q(1, 2)
    else:
        p = Q(2*(3*k-1), 9*k*k)
        assert 2*k*p > 1 and d == 1-k*p+(k-1)*p*p > Q(1,3)
    a = b = 0
    for i in range(len(edges)):
        children = [(a | (1 << i), b), (a, b | (1 << i))]
        a, b = max((p for p in children if weight(*p)), key=lambda p: certificate(*p))
        assert certificate(a,b) >= d
    assert all(len({a >> i & 1 for i in group}) == 1 for group in groups)
    return d


def factor_moments(joint, num_groups, degree, inside=0, outside=0):
    return [sum(joint(S, inside, outside) for S in combinations(range(num_groups), j))
            for j in range(degree+1)]


def evaluate_moments(moments, polynomial):
    vals = [polynomial(j) for j in range(len(moments))]
    answer = 0
    for moment in moments:
        answer += moment*vals[0]
        vals = [y-x for x,y in zip(vals, vals[1:])]
    return answer


def certify_support(joint, h, k):
    moments = factor_moments(joint, h, 2*k)
    for size in range(1, k+1):
        for support in combinations(range(h+1), size):
            if evaluate_moments(moments, lambda x: prod((x-s)**2 for s in support)) == 0:
                return support
    return None


def moment_control():
    h = 4
    exceptional_weight = 2**45
    groups = [(2*i, 2*i+1) for i in range(h)]
    for extra in (0,1):
        n = 2*h+extra
        edges = [(i, (i+1) % n, exceptional_weight if extra and i == n-1 else 1)
                 for i in range(n)]
        weight, joint = split_oracle(n, edges, groups)
        support = certify_support(joint, h, 2)
        assert support == ((0,1) if extra else (1,))
        if extra:
            assert certify_support(joint, h, 1) is None
        for cut in range(1 << n):
            # Each mask here pins its selected edges to be present. This includes infeasible pins.
            moments = factor_moments(joint, h, 1, inside=cut)
            counted = evaluate_moments(moments, lambda j: 1-j) if 0 in support else 0
            assert counted == int(extra == 1 and not (cut >> (n-1)))
        if extra:
            assert weight() == 1+2*h*exceptional_weight
    # A size-three group and a size-two group on the same graph.
    edges = [(a,b,1+i) for i,(a,b) in enumerate(combinations(range(4),2))]
    groups = [(0,1,2), (3,4)]
    weight, joint = split_oracle(4, edges, groups)
    trees = tree_distances(4, [(u,v) for u,v,_ in edges], 3)
    for selected in ((), (0,), (1,), (0,1)):
        direct = sum(prod(w for i,(_,_,w) in enumerate(edges) if mask >> i & 1)
                     for mask in trees if all(len({mask >> i & 1 for i in groups[j]}) == 2
                                              for j in selected))
        assert joint(selected) == direct
    return 1+2*h*exceptional_weight


def gram_control():
    # Six nonconstant groups have rank three, attaining the exchange-support bound.
    groups, edges = [], []
    for j in range(3):
        g = 4*j
        groups.extend(((g, g+2), (g+1, g+3)))
        for v in (2*j, 2*j+1):
            edges.extend(((v,v+1,1), (v,v+1,99 if j == 2 else 1)))
    weight, joint = split_oracle(7, edges, groups)
    total = weight()
    h = len(groups)
    M = [[Q(joint(tuple(sorted({i,j}))), total) for j in range(h)] for i in range(h)]

    def residual(j, selected):
        d = len(selected)
        # Solve the nonsingular Gram system for the projection coefficients.
        a = [[M[i][k] for k in selected]+[M[i][j]] for i in selected]
        for k in range(d):
            pivot = a[k][k]
            assert pivot
            a[k] = [x/pivot for x in a[k]]
            for i in range(d):
                if i != k:
                    f = a[i][k]
                    a[i] = [u-f*v for u,v in zip(a[i],a[k])]
        return M[j][j]-sum(M[j][i]*a[k][-1] for k,i in enumerate(selected))

    def mode_queries(selected, left=()):
        result = 0
        for statuses in product((0,1), repeat=len(selected)):
            include = exclude = 0
            for g, status in zip(selected, statuses):
                mask = sum(1 << e for e in groups[g])
                if status:
                    include |= mask
                else:
                    exclude |= mask
            result += joint(left, include, exclude)
        return Q(result, total)

    reps = []
    for j in range(h):
        if residual(j, reps):
            reps.append(j)
    assert reps == [0,2,4]
    assert mode_queries(reps) == mode_queries(range(h))
    selected = reps[:2]
    p0 = mode_queries(selected)
    error = sum(residual(j, selected) for j in range(h))
    true_splits = sum(mode_queries(selected, (j,)) for j in range(h))
    assert true_splits <= error < p0 == Q(1,4)
    assert 1-error/p0 <= mode_queries(reps)/p0 < 1
    return len(reps), p0, error

if __name__ == '__main__':
    samples = []
    n, edges, _ = ladder(2)
    for a in (Q(1, 2), Q(2), Q(2**(len(edges)+3))):
        samples.append(exact_kernel(n, edges, n-1, a))
    assert samples[-1][2:4] == (2, 2) and samples[-1][-1] >= Q(2, 3)
    n, edges, t = modules(1)
    for a in (Q(1, 2), Q(2), Q(1024)):
        samples.append(exact_kernel(n, edges, t, a))
    assert samples[-1][2:4] == (1, 2)
    rates = [serial_control(b) for b in range(1, 6)]
    print(f'{sum(s[0] for s in samples)} decorated matching weights and '
          f'{sum(s[1] for s in samples)} accepted spanning-tree weights checked.')
    print(f'At fugacity 2: ladder acceptance {samples[1][-1]}, module {samples[4][-1]}.')
    print(f'Fully packed clean counts 2/2 and 1/2; amplified acceptance times 2^b '
          f'is within 1/100 of one in all {len(rates)} serial tests.')
    h, overlap = paired_switch_control()
    print(f'Two-square module distances {dict(sorted(h.items()))}; sharp four-proposal '
          f'overlap on six blocks {overlap}.')
    sites, clean, weighted, lifts, cases = medial_control()
    print(f'Checkerboard K4: {sites} physical sites, {clean} Hamilton switch states, '
          f'weighted minor {weighted}, {lifts} maximum-route subdivision lifts checked.')
    print(f'Mixed hexagon/square determinant counts {cases}; empty and disconnected cases checked.')
    repeated = [correlation_bound(k) for k in (1, 2, 4)]
    rare_denominator = moment_control()
    print(f'Correlated certificates {repeated}; exact rare valid mass 1/{rare_denominator}.')
    rank, ambient, residual = gram_control()
    print(f'Six variable groups compress to rank {rank}; two-representative '
          f'residual bound {residual} is below cell mass {ambient}.')
