"""Exact checks for truncated convolution strata, raw clauses, and reciprocal SAT."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from affine_selector_fourier_groups import affine_clauses, and_clauses
from homogeneous_grid_bias import spaces


def poly_mul(x, y, e):
    ans = 0
    while x:
        b = x & -x
        ans ^= y << (b.bit_length()-1)
        x ^= b
    return ans & ((1 << e)-1)


def inverse(x, e):
    assert x & 1
    ans, step = 1, x ^ 1
    while step:
        ans = poly_mul(ans, 1 ^ step, e)
        step = poly_mul(step, step, e)
    assert poly_mul(x, ans, e) == 1
    return ans


def val(x, e):
    return (x & -x).bit_length()-1 if x else e


def flats(e):
    result = set()
    for basis in spaces(e):
        direction = [0]
        for v in basis:
            direction += [u ^ v for u in direction]
        for b in range(1 << e):
            result.add(frozenset(u ^ b for u in direction))
    return result


def ideal_coset(Y, e):
    for ell in range(e+1):
        low = next(iter(Y)) & ((1 << ell)-1)
        if len(Y) == 1 << (e-ell) and all(y & ((1 << ell)-1) == low for y in Y):
            return low, ell
    return None


def stratum(X, Y, c, e):
    if not c:
        return sum(sum(val(x, e) == v for x in X) * sum(val(y, e) >= e-v for y in Y)
                   for v in range(e+1))
    k = val(c, e)
    d, total = e-k, 0
    mask = (1 << d)-1
    for v in range(k+1):
        xs = [(x >> v) & mask for x in X if val(x, e) == v]
        ys = [(y >> (k-v)) & mask for y in Y if val(y, e) == k-v]
        if not xs or not ys:
            continue
        small, large = sorted((set(xs), set(ys)), key=len)
        pairs = sum(poly_mul(c >> k, inverse(x, d), d) in large for x in small)
        total += pairs * (len(xs)//len(set(xs))) * (len(ys)//len(set(ys)))
    return total


def check_flats():
    checks = ideals = 0
    for e in range(1, 4):
        all_flats = flats(e)
        for X, Y in product(all_flats, repeat=2):
            counts = [0]*(1 << e)
            for x, y in product(X, Y):
                counts[poly_mul(x, y, e)] += 1
            ideal = ideal_coset(Y, e)
            for c, expected in enumerate(counts):
                assert stratum(X, Y, c, e) == expected
                checks += 1
                if ideal is None:
                    continue
                beta, ell = ideal
                actual = 0
                for x in X:
                    v = val(x, e)
                    j = min(e, v+ell)
                    if (poly_mul(x, beta, e) ^ c) & ((1 << j)-1) == 0:
                        actual += 1 << min(v, e-ell)
                assert actual == expected
                ideals += 1
    return checks, ideals


def raw_cnf(e, c, side_rows):
    xs, ys = list(range(1, e+1)), list(range(e+1, 2*e+1))
    counter = 2*e
    clauses = set()
    diagonals = [[] for _ in range(e)]
    for i, x in enumerate(xs):
        for j, y in enumerate(ys[:e-i]):
            counter += 1
            p = counter
            clauses |= and_clauses(x, y, p)
            diagonals[i+j].append(p)
    rows = [(vs, (c >> k) & 1) for k, vs in enumerate(diagonals)]
    rows += [([((xs,ys)[side])[i] for i in inds], b) for side, inds, b in side_rows]
    for variables, b in rows:
        vs = list(variables)
        while len(vs) > 3:
            counter += 1
            clauses |= affine_clauses((vs.pop(), vs.pop(), counter), 0)
            vs.append(counter)
        clauses |= affine_clauses(tuple(vs), b)
    return counter, clauses


def recover(cnf):
    by_scope = defaultdict(set)
    for clause in cnf:
        by_scope[tuple(sorted(map(abs,clause)))].add(clause)
    pairs, remaining = {}, set(cnf)
    for scope, group in by_scope.items():
        if len(scope) != 3 or len(group) != 1:
            continue
        c, = group
        x, y = (-v for v in c if v < 0)
        z, = (v for v in c if v > 0)
        gate = and_clauses(x, y, z)
        assert gate <= remaining and z not in pairs
        remaining -= gate
        pairs[z] = (x, y)
    neighbors = defaultdict(set)
    for x, y in pairs.values():
        neighbors[x].add(y)
        neighbors[y].add(x)
    color = {min(neighbors): 0}
    work = list(color)
    while work:
        v = work.pop()
        for w in neighbors[v]:
            if w not in color:
                color[w] = 1-color[v]
                work.append(w)
            assert color[v] != color[w]
    shores = [sorted([v for v in color if color[v] == i], key=lambda v:-len(neighbors[v]))
              for i in range(2)]
    e = len(shores[0])
    assert len(color) == len(neighbors) == 2*e
    assert all((b in neighbors[a]) == (i+j < e) for i,a in enumerate(shores[0])
               for j,b in enumerate(shores[1]))
    rows = []
    for scope, group in by_scope.items():
        group = group & remaining
        if group:
            recognized = set()
            for bit in range(2):
                template = affine_clauses(scope, bit)
                if template <= group:
                    rows.append((scope, bit))
                    recognized |= template
            assert recognized == group
    # Verify products and solve the affine helpers on each small chosen boundary.
    boundary = set(color) | set(pairs)
    extra = sorted(set(v for scope, _ in rows for v in scope) - boundary)
    count = 0
    for x,y in product(range(1 << e), repeat=2):
        bits = {v: (w >> i)&1 for w, shore in zip((x,y),shores) for i,v in enumerate(shore)}
        bits.update({z:bits[a]&bits[b] for z,(a,b) in pairs.items()})
        pivots = {}
        for scope, bit in rows:
            m = 0
            for v in scope:
                if v in bits:
                    bit ^= bits[v]
                else:
                    m |= 1 << extra.index(v)
            while m and m.bit_length() in pivots:
                old, b = pivots[m.bit_length()]
                m ^= old
                bit ^= b
            if m:
                pivots[m.bit_length()] = (m, bit)
            elif bit:
                break
        else:
            count += 1 << (len(extra)-len(pivots))
    return count


def check_raw():
    rng = Random(31416)
    counts = []
    for e in (2,3,4,5):
        all_rows = [[], [(0, (0,), 1),(1, (0,), 1)], [(0,(0,1),0),(1,(0,1),1)]]
        for rows in all_rows:
            c = rng.randrange(1 << e)
            n, cnf = raw_cnf(e, c, rows)
            names = list(range(1, n+1))
            rng.shuffle(names)
            renamed = {tuple(sorted((1 if v > 0 else -1)*names[abs(v)-1] for v in clause))
                       for clause in cnf}
            expected = sum(poly_mul(x, y, e) == c and
                           all(sum(((x,y)[side] >> i)&1 for i in inds)%2 == b for side,inds,b in rows)
                           for x,y in product(range(1 << e), repeat=2))
            assert recover(renamed) == expected
            counts.append(expected)
    return counts


def combine(a, b, sa=1, sb=1):
    return tuple(sa*x+sb*y for x,y in zip(a,b))


def sparse_positions(n, gates):
    m = n+len(gates)
    base = [tuple(int(j == i) for j in range(m)) for i in range(m)]
    measured, markers = [], []
    for z, gate in enumerate(gates, n):
        i, j = gate if len(gate) == 2 else (gate[0],gate[0])
        f = combine(base[i], base[j], 2, 1)
        measured.append(f)
        markers.append(combine(f, base[z], 1, -2))
    entries = base + markers
    differences = {combine(v,w,1,-1) for items in (entries,measured) for v,w in combinations(items,2)}
    differences.update(combine(combine(v,w,2,1), f, 1,-1) for v,w in product(entries,repeat=2)
                       for f in measured)
    differences = {f for f in differences if any(f)}
    offsets = []
    for i in range(m):
        forbidden = set()
        for f in differences:
            if f[i] and not any(f[i+1:]):
                constant = sum(x*y for x,y in zip(offsets,f))
                if constant % f[i] == 0:
                    forbidden.add(-constant//f[i])
        offsets.append(next(s for s in range(1,len(differences)+2) if s not in forbidden))
    H = max(offsets)  # The proof's larger bound also works.
    D = 20*H+1
    a = [D+s for s in offsets]
    value = lambda f: sum(c*v for c,v in zip(f,a))
    return a, [value(f) for f in markers], [value(f) for f in measured], 3*D+5*H+1


def check_compiler():
    circuits = [(1,[]), (1,[(0,)]), (2,[(0,1)]), (1,[(0,),(0,1)]),
                (2,[(0,1),(2,)]), (2,[(0,),(1,),(2,3)]),
                (2,[(0,1),(0,),(2,3)]), (3,[(0,1),(0,2),(3,4)])]
    counts = []
    assignments = 0
    for n, gates in circuits:
        a, markers, measured, e = sparse_positions(n, gates)
        fixed = 1 | sum(1 << b for b in markers)
        known = inverse(fixed, e)
        cnt = 0
        for u in product(range(2), repeat=len(a)):
            x = fixed | sum(bit << j for bit,j in zip(u,a))
            y = inverse(x, e)
            got = bool(y >> a[-1] & 1)
            for gate, k in zip(gates, measured):
                got &= ((y ^ known) >> k) & 1 == (len(gate) == 1)
            actual = bool(u[-1])
            for z, gate in enumerate(gates, n):
                true_bit = u[gate[0]] & u[gate[1]] if len(gate) == 2 else 1-u[gate[0]]
                actual &= u[z] == true_bit
            assert bool(got) == bool(actual)
            assignments += 1
            cnt += got
        counts.append(cnt)
    return counts, assignments


def span(vectors):
    values = [0]
    for b in vectors:
        values += [a ^ b for a in values]
    return frozenset(values)


def optimal_reciprocal_groups():
    directions = checks = 0
    for e in range(1, 7):
        units = [u for u in range(1, 1 << e, 2)]
        inv = {u: inverse(u, e) for u in units}
        affine = []
        for low_basis in spaces(e-1):
            bs = tuple(b << 1 for b in low_basis)
            U = span(bs)
            additive = all((inv[1] ^ inv[a ^ 1] ^ inv[b ^ 1] ^ inv[a ^ b ^ 1]) == 0
                           for a,b in product(U,repeat=2))
            pivots = [val(x,e) for x in bs]
            assert additive == (len(bs) < 2 or 2*pivots[0]+pivots[1] >= e)
            if additive:
                affine.append(U)
        for low_basis in spaces(e-1):
            bs = tuple(b << 1 for b in low_basis)
            U = span(bs)
            p = [val(x,e) for x in bs]
            best = max((1+sum(j > i and 2*i+j >= e for j in p) for i in p),default=0)
            assert 1 << best == max(len(V) for V in affine if V <= U)
            assert len(bs)-best <= max(0, (e+1)//3-1)
            directions += 1
        for u,a,b in product(units,range(0,1 << e,2),range(0,1 << e,2)):
            lhs = inv[u] ^ inv[u^a] ^ inv[u^b] ^ inv[u^a^b]
            den = poly_mul(poly_mul(u,u^a,e), poly_mul(u^b,u^a^b,e), e)
            assert poly_mul(lhs,den,e) == poly_mul(poly_mul(a,b,e),a^b,e)
            checks += 1
    return directions, checks


if __name__ == "__main__":
    print("arbitrary-flat strata and ideal-coset cases:", check_flats())
    print("optimal direction spaces and second differences:", optimal_reciprocal_groups())
    print("recovered relabeled-CNF counts:", check_raw())
    print("reciprocal circuit counts and complete word checks:", check_compiler())
