"""Framed Schur profiles, binary transmission at cuts, and a matching-forest hardness test."""

from itertools import combinations, product
from random import Random

from balanced_three_readouts import bits, xor, make_graph
from framed_boundary_rank import boundary_witness, brute_boundary, evaluate, lagrangians, parity, subspace
from framed_schur_targets import inverse_rhs
from quadratic_pair_dichotomy import rank
from singer_sat_interfaces import linear, kernel


def graph_space(a):
    k = len(a)
    return frozenset(x | (evaluate(a,x) << k) for x in range(1 << k))


def compose(left, right, k):
    mask = (1 << k) - 1
    return frozenset(v ^ (u & ~mask) for v in left for u in right if not (u^v) & mask)


def embed_relation(relation, columns, k):
    """Incoming port bits pull back contravariantly; outgoing bits push forward."""
    r = len(columns)
    mask = (1 << r) - 1
    return frozenset(x | (linear(columns, w >> r) << k)
                     for x in range(1 << k) for w in relation
                     if evaluate(columns, x) == (w & mask))


def component_port_graph(internal, tags):
    cols = []
    for v in tags:
        if rank(cols + [v]) > len(cols):
            cols.append(v)
    r = len(cols)
    tag_dict = {linear(cols, s): s for s in range(1 << r)}
    local = [tag_dict[t] for t in tags]
    ordinary = [t | (row << r) for t, row in zip(local,internal)]
    ports = [sum(((t >> j) & 1) << (r+i) for i,t in enumerate(local)) for j in range(r)]
    return ports + ordinary, cols


def solve_components(central, pieces):
    k = len(central)
    profiles = {graph_space(central)}
    for internal, tags in pieces:
        graph, cols = component_port_graph(internal, tags)
        r = len(cols)
        assert r <= 2
        local_relations = [embed_relation(w,cols,k) for w,b in lagrangians(r).items()
                           if boundary_witness(graph, list(range(r)), b) is not None]
        profiles = {compose(p, v, k) for p in profiles for v in local_relations}
        assert all(len(p) == 1 << k for p in profiles)
    return profiles


def actual_graph(central, pieces):
    rows = list(central)
    for internal, tags in pieces:
        start = len(rows)
        for i,(row,t) in enumerate(zip(internal,tags)):
            for j in bits(t):
                rows[j] |= 1 << (start+i)
            rows.append(t | (row << start))
    return rows


def two_by_two_signatures(internal, tags):
    result = set()
    for state in product(range(3), repeat=len(tags)):
        active = [i for i,t in enumerate(state) if t]
        a = [sum(((internal[i] >> j) & 1) << v for v,j in enumerate(active)) ^
             ((state[i]-1) << h) for h,i in enumerate(active)]
        responses = inverse_rhs(a,[tags[i] for i in active])
        if responses is None:
            continue
        rows = [xor(w for w,i in zip(responses,active) if tags[i] >> j & 1) for j in range(2)]
        assert (rows[0] >> 1) == (rows[1] & 1)
        result.add((rows[0] & 1) | (rows[1] & 2) | ((rows[0] & 2) << 1))
    return result


def signature_tests(rng):
    count, full, deficient = 0, 0, 0
    for n in range(2,8):
        for _ in range(60):
            edges = {(rng.randrange(i),i) for i in range(1,n)}
            edges.update(e for e in combinations(range(n),2) if rng.randrange(4)==0)
            graph = make_graph(n, edges)
            tags = [rng.randrange(4) for _ in range(n)]
            if rank(tags) != 2:
                continue
            response = two_by_two_signatures(graph,tags)
            holes = set(range(8)) - response
            assert len(holes) <= 2
            if len(set(tags)-{0})==3:
                assert not holes
            elif holes:
                a,b = sorted(set(tags)-{0})
                assert {w & 3 for w in holes} == {a^b}
            count += 1
            full += not holes
            deficient += bool(holes)
    return count, full, deficient


def coloring_instance(n, edges):
    # Each vertex and edge uses a matched helper pair. Nonzero two-bit colors
    # are encoded by adding 11 to the selected endpoint mask.
    pairs = n + len(edges)
    labels = [0]*(2*pairs)
    for e,(u,v) in enumerate(edges):
        for bit in range(2):
            row = 2*e + bit
            for t in (u,v,n+e):
                labels[2*t+bit] |= 1 << row
    k = 2*len(edges)+1
    labels = [v | (parity(v) << (k-1)) for v in labels]
    degree = (1 << (k-1))-1
    central = make_graph(k,[(j,k-1) for j in bits(degree)])
    pieces = [((2,1), labels[2*i:2*i+2]) for i in range(pairs)]
    return central, pieces, degree


def compressed_boundary_tests(rng):
    count = profiles = 0
    for k in (2,3,4):
        for _ in range(22):
            central = make_graph(k,[e for e in combinations(range(k),2) if rng.randrange(2)])
            pieces = []
            for n in (2,3):
                internal = make_graph(n,[e for e in combinations(range(n),2) if rng.randrange(2)])
                cols = rng.sample(range(1,1 << k),2)
                tags = [linear(cols,rng.randrange(4)) for _ in range(n)]
                pieces.append((internal,tags))
            actual = brute_boundary(actual_graph(central,pieces), list(range(k)))
            joined = solve_components(central, pieces)
            assert joined == actual
            count += 1
            profiles += len(joined)
    return count, profiles


def check_reduction():
    count = 0
    for n in range(2,6):
        all_edges = list(combinations(range(n),2))
        edge_sets = range(1 << len(all_edges)) if n <= 4 else [31,255,511,1023]
        for code in edge_sets:
            edges = [e for j,e in enumerate(all_edges) if code >> j & 1]
            central, pieces, target = coloring_instance(n,edges)
            colors = product(range(1,4), repeat=n)
            actual = any(all(c[i] != c[j] for i,j in edges) for c in colors)
            # An edge color is forced by its vertex colors. Bad edge colors
            # would force both ends of its helper pair.
            good = False
            for vertex_states in product((0,1,2), repeat=n):
                required = [3 ^ vertex_states[i] ^ vertex_states[j] for i,j in edges]
                if 3 in required:
                    continue
                selected = list(vertex_states)+required
                labels = [linear(tags,s) for (_,tags),s in zip(pieces,selected)]
                assert xor(labels) == target
                assert all(parity(tag)==0 for _,tags in pieces for tag in tags)
                good = True
            assert actual == good
            count += 1
    return count


if __name__ == '__main__':
    rng = Random(295773)
    print('connected rank-two profile census (total, full, deficient)', signature_tests(rng))
    print('independent arbitrary pieces (systems, exact reachable boundary states)',
          compressed_boundary_tests(rng))
    print(check_reduction(), 'coloring-to-positive-pins instances')
