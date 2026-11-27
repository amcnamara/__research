"""Exact controls for two-sided sequential projection energies and order choice."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def axis(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def proj(x, z):
    scale = dot(x, z)
    return tuple(scale*a for a in z)


def apply(x, axes):
    for z in axes:
        x = proj(x, z)
    return x


def bound(e):
    return 4*e/(1+e)**2 if e<=1 else Q(1)


def projection_checks():
    axes = [axis(t) for t in (Q(0), Q(1, 20), Q(-1, 7), Q(1, 2), Q(-2, 3))]
    cases = 0
    for order in permutations(axes):
        for i, j in combinations(range(len(order)), 2):
            u, v = order[i], order[j]
            inner = order[i+1:j]
            eu = sum((1-dot(u,z)**2 for z in inner), Q(0))
            ev = sum((1-dot(v,z)**2 for z in inner), Q(0))
            u_last, v_last = apply(u, inner), apply(v, reversed(inner))
            lhs = dot(u,v) - dot(u_last, v)
            assert lhs == dot(u,v)-dot(u, v_last)
            assert 1-dot(u_last,u_last) <= bound(eu)
            assert 1-dot(v_last,v_last) <= bound(ev)
            assert lhs*lhs <= min(4, bound(eu)*ev, bound(ev)*eu)
            cases += 1
    return cases


def majorant_terms(exposures, pairs):
    m = len(exposures)
    offset = Q(0)
    terms = {}
    weights = [Q(2)**k for k in range(-9, 10)]
    for i, j in pairs:
        other = [k for k in range(m) if k not in (i,j)]
        u = sum(exposures[i][k] for k in other)
        v = sum(exposures[j][k] for k in other)
        if not u or not v:
            continue
        # Each tuple is (constant, coefficient of E_i, coefficient of E_j).
        options = [(Q(2), Q(0), Q(0))]
        for h in weights:
            options.extend([(Q(0), h, 1/h), (h/2, 1/(2*h), Q(0)), (h/2, Q(0), 1/(2*h))])
        constant, a, b = min(options, key=lambda x: x[0]+(u*x[1]+v*x[2])/3)
        offset += constant
        for k in other:
            key = i, k, j
            terms[key] = terms.get(key, Q(0)) + a*exposures[i][k]+b*exposures[j][k]
    return offset, terms


def conditional(prefix, offset, terms):
    index = {u:i for i,u in enumerate(prefix)}
    value = offset
    for triple, weight in terms.items():
        i, k, j = triple
        first = sorted((a for a in triple if a in index), key=index.get)
        rest = [a for a in triple if a not in index]
        count = passes = 0
        for suffix in permutations(rest):
            order = first+list(suffix)
            passes += order[1] == k
            count += 1
        value += weight*Q(passes,count)
    return value


def ordering_checks():
    n = 6
    axes = [axis(t) for t in (Q(0), Q(1,8), Q(-1,6), Q(1), Q(-3,7), Q(1,2))]
    a = [[1-dot(u,v)**2 for v in axes] for u in axes]
    pairs = [(0,1),(0,2),(1,2),(1,2),(1,3),(2,3),(0,4),(2,4),(3,5)]
    offset, terms = majorant_terms(a, pairs)
    empty = conditional([], offset, terms)
    def score(order):
        index = {v:i for i,v in enumerate(order)}
        return offset+sum(c for (i,k,j), c in terms.items()
                          if (index[i] < index[k]) != (index[j] < index[k]))
    orders = list(permutations(range(n)))
    assert empty == sum(score(order) for order in orders)/len(orders)
    prefix = []
    old = empty
    for _ in range(n):
        candidates = [(conditional(prefix+[v],offset,terms), v) for v in range(n) if v not in prefix]
        assert sum(cost for cost, _ in candidates)/len(candidates) == old
        old, v = min(candidates)
        prefix.append(v)
    assert score(prefix) == old <= empty
    return len(orders), tuple(prefix)


def links(side):
    edges = []
    for i, j in product(range(side), repeat=2):
        for u,v in ((i+2*j,j), (i+2*j+1,j), (i,j+2*i), (i,j+2*i+1)):
            x, y = side*i+j, side*(u%side)+(v%side)
            if x != y:
                edges.append((x, y))
    return edges


def graph_checks():
    side = 4
    n = side**2
    edges = links(side)
    adj = [set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    c, s = axis(Q(1,32))
    def local(site, block):
        if site == block:
            return (c,s)
        if site in adj[block]:
            return None   # Scalar identity.
        return (Q(1),Q(0))
    exposures = [[sum(1-dot(local(i,b),local(j,b))**2 for b in range(n)
                      if local(i,b) is not None and local(j,b) is not None)/Q(n)
                  for j in range(n)] for i in range(n)]
    for i,j in product(range(n),repeat=2):
        assert exposures[i][j] == (Q(0) if i==j or i in adj[j] else 2*s*s/n)
    owner = list(range(n)) + [i for i,j in edges]
    rng = Random(181)
    checked = 0
    for _ in range(4):
        order = rng.sample(range(len(owner)), len(owner))
        pos = {u:r for r,u in enumerate(order)}
        total = Q(0)
        for e,(i,j) in enumerate(edges):
            triples = ((i,j,1),(i,n+e,-1),(j,n+e,-1))
            score = Q(1)
            for x,y,sgn in triples:
                if pos[x]>pos[y]:
                    x,y = y,x
                between = [owner[v] for v in order[pos[x]+1:pos[y]]]
                i0,j0 = owner[x],owner[y]
                base = actual = Q(0)
                for b in range(n):
                    left, right = local(i0,b), local(j0,b)
                    if left is None or right is None:
                        base += left is None and right is None
                        actual += left is None and right is None
                    else:
                        base += dot(left,right)
                        # Equal consecutive qubit axes give the same projection.
                        use = []
                        for k in between:
                            z = local(k,b)
                            if z is not None and (not use or z != use[-1]):
                                use.append(z)
                        actual += dot(apply(left,use),right)
                eu = sum((exposures[i0][v] for v in between), Q(0))
                ev = sum((exposures[j0][v] for v in between), Q(0))
                assert ((actual-base)/n)**2 <= min(bound(eu)*ev, bound(ev)*eu)
                score += sgn*actual/n
                checked += 1
            assert 0 <= score <= 4
            total += score/4
        assert total/len(edges) <= 3*len(owner)*s*s/n
        core_order = [u for u in order if u<n]
        indices = {u:i for i,u in enumerate(core_order)}
        length = sum(abs(indices[i]-indices[j]) for i,j in edges)
        cuts = sum(sum((i in core_order[:k]) != (j in core_order[:k]) for i,j in edges) for k in range(1,n))
        assert length == cuts >= Q(2,5)*(n*n//4)
    # Verify the analytic certificate separation on the stated growing family
    # by exact arithmetic at n=10^10 and for larger n (lower corrections shrink).
    _, sn = axis(Q(1,8192))
    h, d = Q(2,5), 8
    target, sites = Q(1,700000), 10**10
    q_lower = 2*Q(7,5)*sn  # 7/5 < sqrt(2).
    all_order_upper = 3*(1+Q(d,2))*sn*sn
    split_lower = q_lower*(h/(16*d)*(1-Q(1,sites**2))-Q(1+2*d,8*sites))
    assert all_order_upper < target < split_lower
    return checked, all_order_upper, split_lower


def six_class_checks():
    """Exhaust the type orders and cross-check both rectangle expansions."""
    types = tuple(range(6))
    sides = (types[:3], types[3:])
    patterns = [(a, u, v, b) for side in range(2)
                for a, u in permutations(sides[side], 2)
                for v, b in permutations(sides[1-side], 2)]
    assert len(patterns) == 72
    for order in permutations(types):
        assert any(tuple(sorted(p, key=order.index)) == p for p in patterns)

    n = 3
    labels = list(product(types, range(n)))
    rng = Random(3719)
    for sample in range(10):
        if sample:
            rng.shuffle(labels)
        positions = [[labels.index((kind, vertex)) for vertex in range(n)] for kind in types]
        certificates = []
        for a, u, v, b in patterns:
            wa, wu, wv, wb = (positions[k] for k in (a, u, v, b))
            independent_count, graph_count = 0, 0
            for x, y in product(range(n), repeat=2):
                count = sum(wa[x] < first < second < wb[y] for first in wu for second in wv)
                independent_count += count
                graph_count += (255 + n*(x == y))*count
                if count:
                    for split in range(wa[x], wb[y]):
                        charged = sum(wa[x] < k <= split for k in wu)
                        charged += sum(split < k < wb[y] for k in wv)
                        assert charged*n >= count
                    assert n*sum(wa[x] < k < wb[y] for k in wv) >= count
            independent_rect, graph_rect = 0, 0
            for first, second in product(wu, wv):
                if first < second:
                    left = {i for i in range(n) if wa[i] < first}
                    right = {i for i in range(n) if second < wb[i]}
                    size = len(left)*len(right)
                    weight = 255*size + n*len(left & right)
                    assert abs(Q(size, n*n) - Q(weight, 256*n*n)) <= Q(1, 144)
                    independent_rect += size
                    graph_rect += weight
            assert (independent_rect, graph_rect) == (independent_count, graph_count)
            certificates.append((Q(independent_count, n**4), Q(graph_count, 256*n**4)))
        best_uniform, actual_edge = max(certificates)
        assert best_uniform >= Q(1, 72) and actual_edge >= Q(1, 144)
    return 720, 10*len(patterns)


def two_qubit_checks():
    def kron(a, b):
        return [[a[i][j]*b[k][l] for j in range(2) for l in range(2)]
                for i in range(2) for k in range(2)]

    def mul(a, b):
        return [[dot(row, col) for col in zip(*b)] for row in a]

    r = 4
    kappa = Q(1, 8)
    identity = [[1, 0], [0, 1]]
    c, s = axis(kappa/r)
    vectors = [(1, 0), (c, s), (c*c-s*s, 2*c*s)]
    reflections = [[[x, y], [y, -x]] for x, y in vectors]
    obs = [kron(a, identity) for a in reflections] + [kron(identity, a) for a in reflections]
    ident4 = kron(identity, identity)
    for a in obs:
        assert mul(a, a) == ident4
    for i, j in product(range(6), repeat=2):
        ab, ba = mul(obs[i], obs[j]), mul(obs[j], obs[i])
        norm2 = Q(sum((ab[k][l]-ba[k][l])**2 for k, l in product(range(4), repeat=2)), 4)
        if i == j or i//3 != j//3:
            assert norm2 == 0
        else:
            x, y = vectors[i%3]
            z, w = vectors[j%3]
            assert norm2 == 4*(x*w-y*z)**2
            assert (2*kappa/r)**2 <= norm2 <= (8*kappa/r)**2
    # Consecutive opposite outcomes of one main/copy observable have zero amplitude.
    for a in obs[:3]:
        plus = [[Q(ident4[k][l]+a[k][l], 2) for l in range(4)] for k in range(4)]
        minus = [[Q(ident4[k][l]-a[k][l], 2) for l in range(4)] for k in range(4)]
        assert mul(plus, minus) == mul(minus, plus) == [[0]*4 for _ in range(4)]
    assert Q(189, 200)**100 < Q(1, 144)
    sites = 6 + 9*16**100
    kappa = Q(1, 10**7*sites)
    assert 24*sites*kappa**2 < kappa/10000 < kappa/5184
    return 36


if __name__ == '__main__':
    print('Two-sided and intermediate-loss checks:', projection_checks())
    print('All-permutation expectation and greedy order:', ordering_checks())
    comparisons, upper, lower = graph_checks()
    print('Exact block pair correlations:', comparisons)
    print('All-order product upper and split lower at the threshold:',
          f'{float(upper):.9g}', '< 1/700000 <', f'{float(lower):.9g}')
    orders, rectangles = six_class_checks()
    print('Two-qubit type orders, ordered rectangle comparisons and commutator pairs:',
          orders, rectangles, two_qubit_checks())
