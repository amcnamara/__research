"""Constructive fixed-three balanced solver. Graph rows are integer bit masks.

affine_witness(graph, m, n, b) solves sum m_i*u_i + n_i*v_i = b.
Masks m_i,n_i,b encode up to three binary readouts; spins encode u+2*v.
"""

from itertools import combinations, permutations, product
from random import Random

from balanced_three_readouts import (
    basis, bits, det, disjoint, lc, legal, make_graph, xor, zero_components
)


def graph_on(graph, vertices):
    return make_graph(len(vertices), (
        (i, j) for i, j in combinations(range(len(vertices)), 2)
        if graph[vertices[i]] >> vertices[j] & 1))


def restrict_types(graph, labels, types):
    keep = [i for i, t in enumerate(labels) if not t or t in types]
    return graph_on(graph, keep), [labels[i] for i in keep]


def exterior(a, b):
    result = 0
    for k, (i,j) in enumerate(((0,1),(1,2),(2,0))):
        result |= ((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
    return result


def span_shadow(graph, labels):
    """Map all nonedges and a fundamental graph-cycle basis into three bits."""
    n = len(graph)
    values = {0}

    def add(bit):
        if bit not in values:
            values.update([x ^ bit for x in values])

    potential = [None] * n
    for root in range(n):
        if potential[root] is not None:
            continue
        potential[root] = 0
        stack = [root]
        while stack:
            i = stack.pop()
            for j in bits(graph[i]):
                if potential[j] is None:
                    potential[j] = potential[i] ^ exterior(labels[i], labels[j])
                    stack.append(j)
    for i,j in combinations(range(n),2):
        w = exterior(labels[i],labels[j])
        if graph[i] >> j & 1:
            w ^= potential[i] ^ potential[j]
        add(w)
    return values


def pair_witness(graph, labels, components):
    types = sorted(set(labels) - {0})
    for a,b in combinations(types,2):
        if a | b != 7:
            continue
        bv = sum(1 << i for i,t in enumerate(labels) if t == b)
        if any(graph[i] & bv != bv for i,t in enumerate(labels) if t == a):
            return True
        if any({a,b} <= {labels[i] for i in seen} for _,seen in components):
            return True
    return False


def decision_by_coloring(graph, labels):
    # Only called on reduced constant-size graphs.
    sets = [[i for i,t in enumerate(labels) if t >> j & 1] for j in range(3)]
    for color in product(range(4), repeat=len(graph)):
        p = [xor(color[i] for i in group) for group in sets]
        if all(p) and len(set(p)) > 1 and legal(graph,color):
            return True
    return False


def chart_branches(graph, labels, v, w):
    """Each chart sets its new first coordinate at v to zero, then deletes v."""
    assert graph[v] >> w & 1
    keep = [i for i in range(len(graph)) if i != v]
    yield graph_on(graph, keep), [labels[i] for i in keep], 'Z'
    middle = [labels[i] ^ (labels[v] if graph[v] >> i & 1 else 0) for i in keep]
    yield graph_on(lc(graph,v), keep), middle, 'Y'
    last = [labels[v] if i == w else
            labels[i] ^ (labels[v] if graph[w] >> i & 1 else 0) ^
            (labels[w] if graph[v] >> i & 1 else 0) for i in keep]
    pivoted = lc(lc(lc(graph,v),w),v)
    yield graph_on(pivoted,keep), last, 'X'


def universal(graph, labels, t, components, neighbor_type=None):
    marked = [i for i,z in enumerate(labels) if z == t]
    v = marked[0]
    omit = set(marked[1:])
    for component, adjacent in components:
        if any(labels[i] == t for i in adjacent):
            assert all(labels[i] == t for i in adjacent)
            omit.update(bits(component))
    keep = [i for i in range(len(graph)) if i not in omit]
    g = graph_on(graph,keep)
    z = [labels[i] for i in keep]
    v = keep.index(v)
    assert set(bits(g[v])) == {i for i,zi in enumerate(z) if i != v and zi}
    w = next(i for i in bits(g[v]) if neighbor_type is None or z[i] == neighbor_type)
    return any(normal_decision(gg, zz) for gg,zz,_ in chart_branches(g,z,v,w))


def last_three(graph, labels, types, components):
    a_type = next(t for t in types if t.bit_count() == 1)
    b_type, c_type = [t for t in types if t != a_type]
    aa,bb,cc = ([i for i,t in enumerate(labels) if t == g] for g in (a_type,b_type,c_type))
    for b,c in product(bb,cc):
        patterns = {a: ((graph[a] >> b) & 1) + 2*((graph[a] >> c) & 1) for a in aa}
        values = set(patterns.values())
        if 0 in values or (3 in values and len(values) > 1):
            return True
        if any({patterns[i],patterns[j]} == {1,2} and graph[i] >> j & 1
               for i,j in combinations(aa,2)):
            return True
    deficient_b = any(not (graph[b] >> a & 1) for b,a in product(bb,aa))
    deficient_c = any(not (graph[c] >> a & 1) for c,a in product(cc,aa))
    touched = [{labels[i] for i in adjacent} for _,adjacent in components]
    ab = any({a_type,b_type} <= support for support in touched)
    ac = any({a_type,c_type} <= support for support in touched)
    if (deficient_b and ac) or (deficient_c and ab):
        return True
    if deficient_b and deficient_c:
        left = {a for a in aa if graph[a] >> bb[0] & 1}
        right = set(aa) - left
        if any(left & adjacent and right & adjacent for _,adjacent in components):
            return True
        reps = [min(left),min(right),bb[0],cc[0]]
        return decision_by_coloring(graph_on(graph,reps), [labels[i] for i in reps])
    if not deficient_b and not deficient_c and ab and ac:
        return True
    pure = c_type if (deficient_b or (not deficient_c and not ac)) else b_type
    return universal(graph,labels,pure,components)


def suitable(types):
    return (len(types) == 3 and types[0] ^ types[1] != types[2] and
            types[0] & types[1] & types[2] == 0)


def accounted(a, b, types):
    return (a | b) == 7 or any(suitable((a,b,c)) for c in types if c not in (a,b))


def constant_representatives(graph, labels, components):
    groups = {}
    class_at = {}
    for i,t in enumerate(labels):
        if not t:
            continue
        signature = (t, tuple(j for j in bits(graph[i]) if labels[j] and labels[j] != t))
        rep = groups.setdefault(signature,i)
        class_at[i] = rep
    for i,rep in class_at.items():
        assert all(labels[j] != labels[i] or class_at[j] == rep for j in bits(graph[i]) if labels[j])
    for _,adjacent in components:
        assert len({class_at[i] for i in adjacent}) <= 1
    reps = list(groups.values())
    assert len(reps) <= len(set(labels)-{0}) * 2**(len(set(labels)-{0})-1)
    return decision_by_coloring(graph_on(graph,reps), [labels[i] for i in reps])


def normal_decision(graph, labels):
    """Decide the normalized three aggregate conditions."""
    types = sorted(set(labels) - {0})
    linear = span_shadow(graph, labels)
    if not any(w.bit_count() >= 2 for w in linear):
        return False
    if basis(types) <= 2:
        return True
    units = {w for w in linear if w.bit_count() == 1}
    if 2 ** len(units) < len(linear):
        return True
    components = zero_components(graph,labels)
    if pair_witness(graph,labels,components):
        return True
    if len(types) == 3:
        if suitable(types):
            groups = tuple([i for i,t in enumerate(labels) if t == a] for a in types)
            _, reason = disjoint(graph,groups)
            if reason != 'reject':
                return True
            charts = {a: 1 << j for j,a in enumerate(types)}
            natural = span_shadow(graph,[charts.get(t,0) for t in labels])
            pairs = ((types[0],types[1]),(types[1],types[2]),(types[2],types[0]))
            return any((1 << k) in natural and exterior(a,b).bit_count() >= 2
                       for k,(a,b) in enumerate(pairs))
        dominant = next((a for a in types if all(a | b == 7 for b in types if b != a)), None)
        if dominant is not None:
            return universal(graph,labels,dominant,components)
        return last_three(graph,labels,types,components)
    if 7 in types:
        return universal(graph,labels,7,components)
    for triple in combinations(types,3):
        if suitable(triple) and normal_decision(*restrict_types(graph,labels,set(triple))):
            return True
    missing = [(a,b) for a,b in combinations(types,2) if not accounted(a,b,types)]
    if missing:
        assert len(types) == 4 and len(missing) == 1
        # Relabel output bits to the exceptional 1,2,3,5 chart.
        for perm in permutations(range(3)):
            mapped = [sum(((t >> j) & 1) << perm[j] for j in range(3)) for t in labels]
            if set(mapped)-{0} == {1,2,3,5}:
                break
        else:
            raise AssertionError("Unclassified type set")
        labels = mapped
        if normal_decision(*restrict_types(graph,labels,{1,3,5})):
            return True
        aa = [i for i,t in enumerate(labels) if t == 1]
        cc = [i for i,t in enumerate(labels) if t == 5]
        if all(graph[i] >> j & 1 for i,j in product(aa,cc)):
            return universal(graph,labels,5,components,neighbor_type=1)
    return constant_representatives(graph,labels,components)


def readout_dp(m,n,b,allowed):
    """Small output-space DP reconstructing colors from allowed per-site spins."""
    parents = []
    reachable = {0}
    for a,d in zip(m,n):
        layer = {}
        for x in reachable:
            for s in allowed:
                y = x ^ (a if s & 1 else 0) ^ (d if s & 2 else 0)
                layer.setdefault(y,(x,s))
        parents.append(layer)
        reachable = set(layer)
    if b not in reachable:
        return None
    s = []
    for layer in reversed(parents):
        b,c = layer[b]
        s.append(c)
    return s[::-1]


def normal_witness(graph, labels):
    if not normal_decision(graph,labels):
        return None
    history = []
    while any(graph):
        v = next(i for i,row in enumerate(graph) if row)
        w = next(bits(graph[v]))
        for g, z, op in chart_branches(graph,labels,v,w):
            if normal_decision(g,z):
                history.append((v,w,graph[v],graph[w],op))
                graph,labels = g,z
                break
        else:
            raise AssertionError("Accepted graph has no legal contraction")
    s = readout_dp([t & 5 for t in labels],[t & 6 for t in labels],7,range(4))
    assert s is not None
    for v,w,av,aw,op in reversed(history):
        s.insert(v,0)
        if op == 'Y':
            s[v] = xor(s[i] for i in bits(av))
        if op == 'X':
            old_v = s[w] ^ xor(s[i] for i in bits(aw ^ (1 << v)))
            old_w = xor(s[i] for i in bits(av ^ (1 << w)))
            s[v],s[w] = old_v,old_w
    return s


def affine_witness(graph, m, n, b):
    """Each input row is a bit mask; every output mask must belong to range(8)."""
    for allowed in ((0,1), (0,2), (0,3)):
        s = readout_dp(m,n,b,allowed)
        if s is not None:
            return s
    if readout_dp(m,n,b,range(4)) is None:
        return None

    def orthogonal(columns):
        return next(x for x in range(1,8) if (x & b).bit_count() % 2 and
                    all((x & a).bit_count() % 2 == 0 for a in columns))

    alpha = orthogonal(n)
    beta = orthogonal(m)
    gamma = orthogonal([a ^ d for a,d in zip(m,n)])
    labels = [((a & alpha).bit_count() % 2) + 2*((d & beta).bit_count() % 2) +
              4*((a & gamma).bit_count() % 2) for a,d in zip(m,n)]
    return normal_witness(graph,labels)


def verify():
    from balanced_three_readouts import full_words, shadow, accepts

    rng = Random(1583401)
    checked = 0
    raw = 0

    def one_normal(graph, z, direct):
        nonlocal checked
        expected = any(shadow(s, [[i for i,t in enumerate(z) if t >> j & 1]
                                  for j in range(3)]).bit_count() >= 2 for s in direct)
        s = normal_witness(graph,z)
        assert expected == (s is not None), (graph,z,expected,s)
        if s is not None:
            assert legal(graph,s)
            x = xor((t & 5 if c & 1 else 0) ^ (t & 6 if c & 2 else 0) for t,c in zip(z,s))
            assert x == 7, (graph,z,s,x)
        checked += 1

    for n in range(1,5):
        pairs = list(combinations(range(n),2))
        # Every nonzero type set at its minimal size, on every labelled graph
        # through order four. All graph permutations occur in the sweep.
        for mask in range(1 << len(pairs)):
            graph = make_graph(n,[e for i,e in enumerate(pairs) if mask >> i & 1])
            direct = full_words(graph)
            for z in combinations(range(1,8),n):
                one_normal(graph,z,direct)
    for n in range(4,10):
        for _ in range(25):
            graph = make_graph(n,[e for e in combinations(range(n),2) if rng.randrange(2)])
            direct = full_words(graph)
            for _ in range(4):
                z = [rng.randrange(8) for _ in range(n)]
                one_normal(graph,z,direct)
    # Include every subset of the seven types with duplicates and zero helpers.
    for size in range(4,8):
        for distinct in combinations(range(1,8),size):
            z = list(distinct) + [0,rng.choice(distinct)]
            graph = make_graph(len(z), [e for e in combinations(range(len(z)),2) if rng.randrange(2)])
            one_normal(graph,z,full_words(graph))

    for n in range(1,7):
        for _ in range(10):
            graph = make_graph(n,[e for e in combinations(range(n),2) if rng.randrange(2)])
            m = [rng.randrange(8) for _ in range(n)]
            d = [rng.randrange(8) for _ in range(n)]
            attainable = {xor((a if c & 1 else 0) ^ (b if c & 2 else 0)
                              for a,b,c in zip(m,d,s))
                          for s in product(range(4),repeat=n) if legal(graph,s)}
            for target in range(8):
                s = affine_witness(graph,m,d,target)
                assert (s is not None) == (target in attainable), (graph,m,d,target)
                if s is not None:
                    assert legal(graph,s)
                    assert xor((a if c & 1 else 0) ^ (b if c & 2 else 0)
                               for a,b,c in zip(m,d,s)) == target
                raw += 1
    z = [4,5,7,1]
    graph = make_graph(4,[(0,1),(0,2),(1,2),(1,3),(2,3)])
    assert accepts(graph,z)
    assert all(not accepts(*restrict_types(graph,z,set(ts))) for ts in combinations(z,3))
    edge = make_graph(2,[(0,1)])
    assert {t for t in range(8) if affine_witness(edge,[5,0],[4,2],t) is not None} == set(range(7))
    for g,p,expected in ((make_graph(3,[(0,1)]),[1,2,4],{0,1,2,4,5,6}),
                         (make_graph(4,[(0,3),(1,2)]),[1,1,2,4],set(range(7)))):
        ordinary = {xor(p[i] for i in bits(x)) for x in range(1 << len(g))
                    if all(not ((x >> i & 1) and (row & x).bit_count() % 2) for i,row in enumerate(g))}
        assert ordinary == expected
    matching = make_graph(4,[(0,3),(1,2)])
    cols = [1,1,2,4]
    for chart in combinations((1,2,4,7),3):
        transformed = [sum(((r & z).bit_count()%2) << i for i,r in enumerate(chart))
                       for z in cols]
        assert normal_witness(matching,transformed) is not None
    print("constructed and compared", checked, "normalized and", raw, "raw cases; four-type counterexample")


if __name__ == '__main__':
    verify()
