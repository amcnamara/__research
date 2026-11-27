"""Exact radial strand counts, unsigned vertex/face rank, and matching-fiber reconstruction."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd

from selecting_nonseparating_matchings import components, edge, matchings, neighbors


def prism(n):
    return [tuple(range(n)),tuple(range(n,2*n))]+[(j,(j+1)%n,(j+1)%n+n,j+n) for j in range(n)]


def truncate(faces,vertex):
    """Truncate one cubic site in the supplied sphere embedding."""
    n = max(max(f) for f in faces)+1
    adj = sorted({w for f in faces if vertex in f for i,v in enumerate(f) if v==vertex
                  for w in (f[i-1],f[(i+1)%len(f)])})
    assert len(adj)==3
    ports = {w:n+i for i,w in enumerate(adj)}
    out = []
    for f in faces:
        if vertex not in f:
            out.append(f)
            continue
        p = f.index(vertex)
        out.append(f[:p]+(ports[f[p-1]],ports[f[(p+1)%len(f)]] )+f[p+1:])
    out.append(tuple(ports.values()))
    return out


def mesh(faces):
    incident = defaultdict(list)
    for j,f in enumerate(faces):
        assert len(f)==len(set(f))
        for u,v in zip(f,f[1:]+f[:1]):
            incident[edge(u,v)].append(j)
    assert all(len(row)==2 for row in incident.values())
    sites = sorted({u for f in faces for u in f})
    edges = sorted(incident)
    assert len(sites)-len(edges)+len(faces)==2
    strand = defaultdict(list)
    for (u,v),(f,g) in incident.items():
        for a,b in [((u,f),(v,g)),((v,f),(u,g))]:
            strand[a].append(b)
            strand[b].append(a)
    assert all(len(row)==2 for row in strand.values())
    unseen = set(strand)
    lengths = []
    while unseen:
        start = next(iter(unseen))
        at,prev = start,None
        n = 0
        while at in unseen:
            unseen.remove(at)
            n += 1
            nxt = next(a for a in strand[at] if a!=prev)
            prev,at = at,nxt
        assert at==start and n%2==0
        lengths.append(n)
    rows = [[int(u in e) for e in edges] for u in sites]
    rows.extend([int(j in incident[e]) for e in edges] for j in range(len(faces)))
    return sites,edges,rows,sorted(lengths)


def elimination(rows):
    m = len(rows)
    n = len(rows[0])
    A = [[F(v) for v in row]+[F(i==j) for j in range(m)] for i,row in enumerate(rows)]
    pivots = []
    for col in range(n):
        k = len(pivots)
        ix = next((i for i in range(k,m) if A[i][col]),None)
        if ix is None:
            continue
        A[k],A[ix] = A[ix],A[k]
        p = A[k][col]
        A[k] = [x/p for x in A[k]]
        for i,row in enumerate(A):
            if i!=k and row[col]:
                mul = row[col]
                A[i] = [v-mul*w for v,w in zip(row,A[k])]
        pivots.append(col)
    return A,pivots


def binary_fibers(rows, site_count, fibers, expected_nullity):
    """Solve each Boolean parity system in full before filtering for perfectness."""
    m, n = len(rows), len(rows[0])
    masks = [sum(v << j for j, v in enumerate(row)) for row in rows]
    reduced = [mask | (1 << (n+i)) for i, mask in enumerate(masks)]
    pivots = []
    for j in range(n):
        k = len(pivots)
        pivot = next((i for i in range(k, m) if reduced[i] >> j & 1), None)
        if pivot is None:
            continue
        reduced[k], reduced[pivot] = reduced[pivot], reduced[k]
        for i in range(m):
            if i != k and reduced[i] >> j & 1:
                reduced[i] ^= reduced[k]
        pivots.append(j)
    free = sorted(set(range(n)) - set(pivots))
    assert len(free) == expected_nullity
    parity_groups = defaultdict(set)
    for score, words in fibers.items():
        syndrome = (1 << site_count) - 1
        syndrome |= sum((v & 1) << (site_count+i) for i, v in enumerate(score))
        parity_groups[syndrome].update(sum(v << j for j, v in enumerate(w)) for w in words)
    for syndrome, words in parity_groups.items():
        rhs = [((row >> n) & syndrome).bit_count() % 2 for row in reduced]
        assert not any(rhs[len(pivots):])
        perfect = set()
        for z in range(1 << len(free)):
            word = sum(((z >> t) & 1) << j for t, j in enumerate(free))
            for i, j in enumerate(pivots):
                word |= (rhs[i] ^ ((reduced[i] & word).bit_count() & 1)) << j
            test = sum(((word & mask).bit_count() & 1) << i for i, mask in enumerate(masks))
            assert test == syndrome
            if all((word & mask).bit_count() == 1 for mask in masks[:site_count]):
                perfect.add(word)
        assert perfect == words
    return len(pivots), dict(sorted(Counter(map(len, parity_groups.values())).items()))


def tree_count(sites, edges):
    """Kirchhoff cofactor by exact fraction-free symmetric elimination."""
    adj = neighbors(edges, sites)
    minor = [[len(adj[u]) if u == v else -int(v in adj[u]) for v in sites[:-1]]
             for u in sites[:-1]]
    previous = 1
    for j in range(len(minor) - 1):
        pivot = minor[j][j]
        assert pivot > 0
        for a in range(j+1, len(minor)):
            for b in range(j+1, len(minor)):
                numerator = pivot*minor[a][b] - minor[a][j]*minor[j][b]
                assert numerator % previous == 0
                minor[a][b] = numerator // previous
        previous = pivot
    return minor[-1][-1]


def control(faces):
    sites,edges,rows,lengths = mesh(faces)
    A,pivots = elimination(rows)
    free = sorted(set(range(len(edges)))-set(pivots))
    assert len(free)==len(lengths)-1
    face_rows = rows[len(sites):]
    fibers = defaultdict(set)
    for M in matchings(neighbors(edges,sites),set(sites)):
        word = tuple(int(e in M) for e in edges)
        score = tuple(sum(a*b for a,b in zip(word,row)) for row in face_rows)
        fibers[score].add(word)
    for score,actual in fibers.items():
        b = (1,)*len(sites)+score
        side = [sum(x*y for x,y in zip(a[len(edges):],b)) for a in A]
        assert not any(side[len(pivots):])
        recovered = set()
        for pin in product(range(2), repeat=len(free)):
            word = [0]*len(edges)
            for i,v in zip(free,pin):
                word[i] = v
            for j,p in enumerate(pivots):
                word[p] = side[j]-sum(A[j][i]*v for i,v in zip(free,pin))
            if all(x in (0,1) for x in word):
                recovered.add(tuple(word))
        assert recovered==actual
    binary_rank, parity_hist = binary_fibers(rows, len(sites), fibers, len(free))
    tau = tree_count(sites, edges)
    assert (tau % 2 == 1) == (len(lengths) == 1)
    return len(edges), lengths, len(pivots), dict(sorted(Counter(map(len, fibers.values())).items())), binary_rank, parity_hist, tau


def prism_pole():
    """Trace all interior flag paths and enumerate every terminal Hamilton path."""
    faces = prism(3)
    touching = defaultdict(list)
    for j, boundary in enumerate(faces):
        for u, v in zip(boundary, boundary[1:] + boundary[:1]):
            touching[edge(u, v)].append(j)
    arcs = defaultdict(set)
    for (u, v), (f, g) in touching.items():
        if 0 in (u, v):
            continue
        for a, b in [((u, f), (v, g)), ((u, g), (v, f))]:
            arcs[a].add(b)
            arcs[b].add(a)
    paths = set()
    used = set()
    for start in arcs:
        if len(arcs[start]) != 1 or start in used:
            continue
        component = {start}
        at, previous = start, None
        while arcs[at] - {previous}:
            nxt, = arcs[at] - {previous}
            assert nxt not in component
            component.add(nxt)
            previous, at = at, nxt
        paths.add(frozenset((start, at)))
        used.update(component)
    assert used == set(arcs)
    assert paths == {frozenset(pair) for pair in [
        ((1, 0), (2, 0)), ((1, 2), (3, 4)), ((2, 4), (3, 2))]}
    for first, last in combinations((1, 2, 3), 2):
        middle = set(range(1, 6)) - {first, last}
        count = 0
        for order in permutations(middle):
            route = (first,) + order + (last,)
            count += all(edge(u, v) in touching for u, v in zip(route, route[1:]))
        assert count == 1
    return len(paths), len(used)


def plug(faces, site, order):
    """Exterior neighbors in order attach to top 1, top 2, and bottom 0."""
    base = max(max(f) for f in faces)
    ports = dict(zip(order, (1, 2, 3)))
    arcs = {(1, 2): (1, 2), (1, 3): (1, 4, 3), (2, 3): (2, 5, 3)}
    result = []
    for f in faces:
        if site not in f:
            result.append(f)
            continue
        i = f.index(site)
        a, b = ports[f[i - 1]], ports[f[(i + 1) % len(f)]]
        path = arcs[edge(a, b)]
        if a > b:
            path = path[::-1]
        result.append(f[:i] + tuple(base + p for p in path) + f[i + 1:])
    result.extend(tuple(base + v for v in f) for f in ((3, 4, 5), (1, 2, 5, 4)))
    return result, {edge(site, v): edge(v, base + p) for v, p in ports.items()}


def hamilton_cycles(sites, edges):
    adj = neighbors(edges, sites)
    return {cycle for matching in matchings(adj, set(sites))
            if components(cycle := frozenset(edges) - matching, sites) == 1}


def strand_reduction(faces):
    sites, edges, _, lengths = mesh(faces)
    initial_count = len(lengths)
    cycles = hamilton_cycles(sites, edges)
    n = len(sites)
    while len(lengths) > 1:
        adj = neighbors(edges, sites)
        # Which wedge remains straight is the only choice at a cubic site.
        for site, partners in adj.items():
            a, b, c = sorted(partners)
            for order in ((a, b, c), (b, c, a), (c, a, b)):
                new_faces, replacement = plug(faces, site, order)
                new_sites, new_edges, _, new_lengths = mesh(new_faces)
                if len(new_lengths) == len(lengths) - 1:
                    break
            else:
                continue
            break
        else:
            raise AssertionError("No strand-merging wedge")
        for x, y in combinations(new_sites, 2):
            keep = set(new_sites) - {x, y}
            assert components([e for e in new_edges if keep.issuperset(e)], keep) == 1
        new_cycles = hamilton_cycles(new_sites, new_edges)
        inverse = {replacement.get(e, e): e for e in edges}
        contracted = Counter(frozenset(inverse[e] for e in cycle if e in inverse)
                             for cycle in new_cycles)
        assert contracted == Counter({cycle: 1 for cycle in cycles})
        for mapped, old in inverse.items():
            assert sum(mapped in cycle for cycle in new_cycles) == sum(old in cycle for cycle in cycles)
        assert control(new_faces)[1] == new_lengths
        faces, sites, edges, lengths, cycles = new_faces, new_sites, new_edges, new_lengths, new_cycles
    assert len(sites) == n + 4 * (initial_count - 1)
    assert control(faces)[2] == len(edges)
    return initial_count - 1, len(sites), len(cycles)


if __name__=="__main__":
    tetra = list(combinations(range(4),3))
    graphs = [("tetrahedron",tetra)]+[(f"prism {n}",prism(n)) for n in range(3,11)]
    for k in range(3):
        faces = truncate(tetra if k==0 else faces,k)
        graphs.append((f"truncated tetrahedron {k+1}",faces))
    for name,faces in graphs:
        result = control(faces)
        if name.startswith("prism "):
            n = int(name.split()[1])
            assert result[1] == [6*n//gcd(n,4)]*gcd(n,4)
        print(name, "edges, strand lengths, Q rank/fibers, GF(2) rank/fibers, tree count", *result)
    print("prism-pole paths and flags", prism_pole())
    for name, faces in graphs[:7]:
        print(name, "strand mergers, final sites, exact Hamilton cycles", *strand_reduction(faces))
