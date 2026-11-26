"""Finite audits for clause-derived fields, slope moments, and product charts."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from artin_schreier_interfaces import Field


def bits(u):
    while u:
        b = u & -u
        yield b.bit_length() - 1
        u ^= b


def xor(items):
    a = 0
    for b in items:
        a ^= b
    return a


def linear(columns, word):
    return xor(columns[j] for j in bits(word))


def echelon(vectors):
    by_pivot = {}
    for v in vectors:
        while v and v.bit_length() - 1 in by_pivot:
            v ^= by_pivot[v.bit_length() - 1]
        if v:
            by_pivot[v.bit_length() - 1] = v
    return by_pivot


def kernel(equations, n):
    pivots = echelon(equations)
    result = []
    for j in range(n):
        if j not in pivots:
            u = 1 << j
            for i, v in sorted(pivots.items()):
                if (u & v).bit_count() % 2:
                    u |= 1 << i
            result.append(u)
    return result


def product_matrix(left, right):
    return [linear(left, r) for r in right]


def invert(columns):
    n = len(columns)
    basis = echelon((a << n) | (1 << i) for i, a in enumerate(columns))
    result = []
    for i in range(n):
        v = 1 << (n + i)
        while v.bit_length() > n:
            if v.bit_length() - 1 not in basis:
                raise ValueError("singular")
            v ^= basis[v.bit_length() - 1]
        result.append(v)
    return result


def pack(mat, n):
    return sum(col << (n * i) for i, col in enumerate(mat))


def unpack(code, n):
    return [(code >> (n * i)) & ((1 << n) - 1) for i in range(n)]


def combine(polys):
    result = set()
    for poly in polys:
        result.symmetric_difference_update(poly)
    return result


def polynomial_on_scope(scope, group):
    forbidden = set()
    for word in range(1 << len(scope)):
        if any(not any(((word >> scope.index(abs(lit) - 1)) & 1) == (lit > 0)
                       for lit in clause) for clause in group):
            forbidden.add(word)
    anf = [int(s in forbidden) for s in range(1 << len(scope))]
    for j in range(len(scope)):
        for u in range(len(anf)):
            if u >> j & 1:
                anf[u] ^= anf[u ^ (1 << j)]
    return {sum(1 << scope[i] for i in bits(u)) for u, c in enumerate(anf) if c}


def decode_clauses(clauses):
    groups = {}
    for clause in clauses:
        scope = tuple(sorted(abs(lit) - 1 for lit in clause))
        assert len(scope) == len(set(scope)) <= 3
        groups.setdefault(scope, set()).add(tuple(sorted(clause)))
    polys, consumed = [], set()
    for scope in sorted(groups, key=lambda g: (-len(g), g)):
        live = groups[scope] - consumed
        if not live:
            continue
        poly = polynomial_on_scope(scope, live)
        if any(m.bit_count() == 3 for m in poly):
            shorter = sorted(set.union(set(), *(groups.get(small, set())
                             for l in (1, 2) for small in combinations(scope, l))) - consumed)
            for size in range(1, len(shorter) + 1):
                choice = next((extra for extra in combinations(shorter, size)
                               if all(m.bit_count() < 3 for m in
                                      polynomial_on_scope(scope, live | set(extra)))), None)
                if choice:
                    poly = polynomial_on_scope(scope, live | set(choice))
                    consumed.update(choice)
                    break
        polys.append(poly)
    return polys


def gate(clauses, variables, accept):
    for word in range(1 << len(variables)):
        values = [(word >> i) & 1 for i in range(len(variables))]
        if not accept(*values):
            clauses.append(tuple(-(v + 1) if val else v + 1 for v, val in zip(variables, values)))


def multiplication_cnf(field, pairs, offsets, rng, compressed=False):
    s = field.n
    wires = 2 * s * pairs
    clauses = []
    summands = [[] for _ in range(s)]
    for j, a, b in product(range(pairs), range(s), range(s)):
        x, y = 2 * s * j + a, 2 * s * j + s + b
        z = wires
        wires += 1
        if compressed:
            clauses += [(-(z+1), x+1), (-(z+1), y+1), (z+1, -(x+1), -(y+1))]
        else:
            gate(clauses, [x, y, z], lambda v, w, u: v*w == u)
        for k in bits(field.mul(1 << a, 1 << b)):
            summands[k].append(z)
    for k, terms in enumerate(summands):
        terms += [v for v in range(2 * s * pairs) if rng.randrange(5) == 0]
        partial = terms[0]
        for v in terms[1:]:
            gate(clauses, [partial, v, wires], lambda x, y, z: x ^ y == z)
            partial = wires
            wires += 1
        gate(clauses, [partial], lambda x: x == ((offsets >> k) & 1))
    rename = list(range(wires))
    rng.shuffle(rename)
    fresh = [tuple((rename[abs(lit)-1] + 1) * (1 if lit > 0 else -1) for lit in clause)
             for clause in clauses]
    rng.shuffle(fresh)
    return fresh, wires, {rename[i] for i in range(2 * s * pairs)}


def polar(poly, n):
    columns = [0] * n
    for w in poly:
        if w.bit_count() == 2:
            a, b = list(bits(w))
            columns[a] |= 1 << b
            columns[b] |= 1 << a
    return columns


def private_projection(polys, n):
    rad = kernel([c for p in polys for c in polar(p, n) if c], n)
    # In these randomly renamed gate presentations the radical is coordinate.
    assert all(v.bit_count() == 1 for v in rad)
    private = {v.bit_length() - 1 for v in rad}
    directions = [sum((v in p) << i for i, p in enumerate(polys)) for v in rad]
    survivors = kernel(directions, len(polys))
    data = sorted(set(range(n)) - private)
    rename = {v: j for j, v in enumerate(data)}
    projected = []
    for selector in survivors:
        p = combine(polys[j] for j in bits(selector))
        assert all(not (set(bits(mon)) & private) for mon in p)
        if p:
            projected.append({sum(1 << rename[v] for v in bits(mon)) for mon in p})
    return projected, data


def generated_field(polars):
    n = len(polars[0])
    inv = invert(polars[0])
    generators = [product_matrix(inv, p) for p in polars]
    assert all(product_matrix(a, b) == product_matrix(b, a)
               for a, b in combinations(generators, 2))
    basis = [pack([1 << j for j in range(n)], n)]
    used = 0
    while used < len(basis):
        base = unpack(basis[used], n)
        used += 1
        for g in generators:
            v = pack(product_matrix(base, g), n)
            if len(echelon(basis + [v])) > len(basis):
                basis.append(v)
    squares = [pack(product_matrix(unpack(v, n), unpack(v, n)), n) for v in basis]
    assert len(echelon(squares)) == len(basis)
    assert len(echelon([a ^ b for a, b in zip(squares, basis)])) == len(basis) - 1
    return len(basis)


def field_kernel(field, rows, width):
    mat = [list(r) for r in rows]
    pivots = []
    for j in range(width):
        i = next((i for i in range(len(pivots), len(mat)) if mat[i][j]), None)
        if i is None:
            continue
        k = len(pivots)
        mat[k], mat[i] = mat[i], mat[k]
        scale = field.power(mat[k][j], field.order - 2)
        mat[k] = [field.mul(v, scale) for v in mat[k]]
        for i in range(len(mat)):
            if i != k and mat[i][j]:
                factor = mat[i][j]
                mat[i] = [v ^ field.mul(factor, w) for v, w in zip(mat[i], mat[k])]
        pivots.append(j)
    free = next((j for j in range(width) if j not in pivots), None)
    if free is None:
        return None
    word = [0] * width
    word[free] = 1
    for i, j in enumerate(pivots):
        word[j] = mat[i][free]
    return word


def decode_scalar(field, inputs, values, h):
    def frobs(x):
        return [field.power(x, 1 << j) for j in range(h + 1)]
    eqs = [frobs(v) + frobs(u) for u, v in zip(inputs, values)]
    word = field_kernel(field, eqs, 2 * h + 2)
    if word is None:
        return None
    for j, e in enumerate(word[:h + 1]):
        if e:
            ratio = field.mul(word[h + 1 + j], field.power(e, field.order - 2))
            return field.power(ratio, 1 << ((field.n - j) % field.n))
    raise AssertionError("zero error locator")


def avoid_low_rank(field, alpha, error):
    # Inputs are a full binary basis; subspace case uses a zero extension.
    image = list(echelon(error).values())
    equations = []
    for z in image:
        products = [linear(error, field.mul(1 << j, z)) for j in range(field.n)]
        for i in range(field.n):
            equations.append(sum(((u >> i) & 1) << j for j, u in enumerate(products)))
    xi = kernel(equations, field.n)[0]
    return alpha ^ field.power(xi, field.order - 2)


def half_rows(field, a, channels, offsets):
    surviving = [1 << i for i in range(len(a))]
    xs = []
    for c in channels:
        choices = []
        for x in (0, 1):
            vals = [linear(c, u) ^ field.mul(x, linear(a, u)) for u in surviving]
            equations = [sum(((v >> i) & 1) << j for j, v in enumerate(vals))
                         for i in range(field.n)]
            choices.append([linear(surviving, v) for v in kernel(equations, len(surviving))])
        x = min(range(2), key=lambda j: len(choices[j]))
        surviving = choices[x]
        xs.append(x)
    assert not surviving
    system = [sum(field.trace(field.mul(1 << j, c[i] ^ field.mul(xs[k], a[i]))) <<
                  (k * field.n + j) for k, c in enumerate(channels) for j in range(field.n))
              for i in range(len(a))]
    piv = echelon([(u << 1) | ((offsets >> i) & 1) for i, u in enumerate(system)])
    assert 0 not in piv
    word = 1
    for j, row in sorted(piv.items()):
        if (word & row).bit_count() % 2:
            word |= 1 << j
    ys = word >> 1
    assert all((u & ys).bit_count() % 2 == ((offsets >> i) & 1)
               for i, u in enumerate(system))


def field_det(field, rows):
    mat = [list(row) for row in rows]
    result = 1
    for j in range(len(mat)):
        i = next((i for i in range(j, len(mat)) if mat[i][j]), None)
        if i is None:
            return 0
        mat[j], mat[i] = mat[i], mat[j]
        value = mat[j][j]
        result = field.mul(result, value)
        inv = field.power(value, field.order - 2)
        for i in range(j + 1, len(mat)):
            k = field.mul(mat[i][j], inv)
            mat[i] = [a ^ field.mul(k, b) for a, b in zip(mat[i], mat[j])]
    return result


def slope_checks(field, rng):
    s, q = field.n, field.order
    tests = recovered = 0
    for trial in range(8):
        coeff = ([rng.randrange(q) for _ in range(s)] if trial else
                 [rng.randrange(q), rng.randrange(1, q)] + [0] * (s-2))
        values = [xor(field.mul(a, field.power(u, 1 << i)) for i, a in enumerate(coeff))
                  for u in range(q)]
        holes = set(range(q)) - {field.mul(values[u], field.power(u, q-2)) for u in range(1, q)}
        assert len(holes) % 2
        moments = []
        for j in range(q - 1):
            J = list(bits(j))
            moment = field_det(field, [[field.power(coeff[(t-b) % s], 1 << b) for t in J]
                                       for b in J])
            assert moment == xor(field.power(x, j) for x in holes)
            moments.append(moment)
            tests += 1
        k = len(holes)
        if 2*k < q:
            rows = [moments[i:i+k] + [moments[i+k]] for i in range(k)]
            assert field_det(field, [r[:k] for r in rows])
            locator = field_kernel(field, rows, k + 1)
            assert locator[-1] == 1
            assert holes == {x for x in range(q)
                             if not xor(field.mul(l, field.power(x, i)) for i, l in enumerate(locator))}
            recovered += 1
    return tests, recovered


def raw_witness(clauses, polys, data, output_constraints):
    value = next(w for w in range(1 << len(data))
                 if not any(sum((w & t) == t for t in p) % 2 for p in output_constraints))
    assignment = sum(((value >> i) & 1) << v for i, v in enumerate(data))
    private = sorted({abs(lit) - 1 for clause in clauses for lit in clause} - set(data))
    eqs = []
    for p in polys:
        rhs = sum((t & assignment) == t for t in p) % 2
        eqs.append((sum(((1 << v) in p) << i for i, v in enumerate(private)) << 1) | rhs)
    piv = echelon(eqs)
    assert 0 not in piv
    solution = 1
    for j, row in sorted(piv.items()):
        if (solution & row).bit_count() % 2:
            solution ^= 1 << j
    assignment |= sum(((solution >> (j+1)) & 1) << v for j, v in enumerate(private))
    assert all(any(((assignment >> (abs(lit)-1)) & 1) == (lit > 0) for lit in c) for c in clauses)


class TwoElements:
    n, order = 1, 2

    @staticmethod
    def mul(a, b):
        return a & b


def transpose(matrix, n):
    return [sum(((col >> i) & 1) << j for j, col in enumerate(matrix)) for i in range(n)]


def hidden_basis(n, rng):
    mat = [1 << j for j in range(n)]
    for _ in range(n * n):
        j, k = rng.sample(range(n), 2)
        mat[j] ^= mat[k]
    return mat


def adjoint_components(polars, reduced=True):
    n = len(polars[0])
    square = n * n
    identity = pack([1 << j for j in range(n)], n)
    eqs = []
    for mat in polars:
        for i in range(n):
            for j in range(n):
                # (S^T B)[i,j] is column i of S dotted with column j of B.
                eqs.append((mat[j] << (i*n)) ^ (mat[i] << (square+j*n)))
    right = list(echelon(v >> square for v in kernel(eqs, 2*square)).values())
    right_matrices = [unpack(v, n) for v in right]
    constraints = []
    for a in right_matrices:
        values = [pack(product_matrix(a, b), n) ^ pack(product_matrix(b, a), n)
                  for b in right_matrices]
        constraints.extend(transpose(values, square))
    center = [linear(right, v) for v in kernel(constraints, len(right))]

    def multiply(a, b):
        return pack(product_matrix(unpack(a, n), unpack(b, n)), n)

    squares = [multiply(a, a) for a in center]
    assert (len(echelon(squares)) == len(center)) == reduced
    fixed = [linear(center, v) for v in
             kernel(transpose([a ^ b for a, b in zip(squares, center)], square), len(center))]
    todo = [identity]
    components = []
    while todo:
        e = todo.pop()
        f = next((a for v in fixed if (a := multiply(e, v)) not in (0, e)), None)
        if f is None:
            local = list(echelon(multiply(e, a) for a in center).values())
            components.append((e, len(local)))
        else:
            todo.extend([f, e ^ f])
    if not reduced:
        return components
    reference = 0
    for e, _ in components:
        proj = unpack(e, n)
        restricted = []
        for B in polars:
            part = product_matrix(B, proj)
            assert part == product_matrix(transpose(proj, n), B)
            if any(part):
                assert len(echelon(part)) == len(echelon(proj))
                restricted.append(pack(part,n))
        reference ^= restricted[0]
    base = unpack(reference,n)
    inv = invert(base)
    for c in map(lambda v: unpack(v,n), center):
        assert product_matrix(base,c) == product_matrix(transpose(c,n),base)
    assert all(len(echelon(center + [pack(product_matrix(inv,B),n)])) == len(center) for B in polars)
    return components


def polynomial_product_cnf(fields, rng):
    size = sum(f.n for f in fields)
    wires = 2*size
    parts = [[] for _ in range(size)]
    clauses = []
    offset = 0
    for f in fields:
        for i, j in product(range(f.n), repeat=2):
            gate(clauses, [offset+i, size+offset+j, wires], lambda a, b, z: z == a*b)
            for k in bits(f.mul(1 << i, 1 << j)):
                parts[offset+k].append(wires)
            wires += 1
        offset += f.n
    for terms in parts:
        terms.extend(i for i in range(2*size) if rng.getrandbits(1))
        partial = terms[0]
        for v in terms[1:]:
            gate(clauses, [partial, v, wires], lambda a, b, z: z == a ^ b)
            partial, wires = wires, wires+1
        target = rng.getrandbits(1)
        gate(clauses, [partial], lambda z: z == target)
    rename = rng.sample(range(wires), wires)
    return [tuple((rename[abs(lit)-1]+1)*(1 if lit>0 else -1) for lit in c) for c in clauses], wires


def product_perturbation(fields, rng, all_fibers=False):
    n = sum(f.n for f in fields)
    q = 1 << n
    P, Q = [[rng.randrange(q) for _ in range(n)] for _ in range(2)]
    starts = []
    begin = 0
    for f in fields:
        starts.append(begin)
        begin += f.n

    def multiplied(x, y):
        return xor(f.mul((x >> i) % f.order, (y >> i) % f.order) << i
                   for i, f in zip(starts, fields))

    x = 0
    for i, f in zip(starts, fields):
        end = i+f.n
        mask = (1 << end)-1
        for t in range(f.order):
            candidate = x ^ (t << i)
            prefix = [(col ^ multiplied(candidate, 1 << j)) & mask for j, col in enumerate(Q[:end])]
            if len(echelon(prefix)) == end:
                x = candidate
                break
        else:
            raise AssertionError("singular entire scalar field")
    target = rng.randrange(q)
    y = linear(invert([col ^ multiplied(x, 1 << j) for j, col in enumerate(Q)]), target ^ linear(P,x))
    assert multiplied(x,y) ^ linear(P,x) ^ linear(Q,y) == target
    if all_fibers:
        counts = [0]*q
        for x, y in product(range(q), repeat=2):
            counts[multiplied(x,y) ^ linear(P,x) ^ linear(Q,y)] += 1
        assert all(c % 2 for c in counts)
    return q if all_fibers else 0


def product_checks(rng):
    fields_by_size = {1: TwoElements(), 2: Field(2), 3: Field(3), 4: Field(4)}
    raw = hidden = odd = witnesses = singular_rows = 0
    for sizes in [(1,1,1), (1,2), (2,2), (2,3), (1,1,2)]:
        fields = [fields_by_size[s] for s in sizes]
        cnf, n = polynomial_product_cnf(fields, rng)
        polys = decode_clauses(cnf)
        recovered, data = private_projection(polys, n)
        polars = [polar(p, len(data)) for p in recovered]
        assert sorted(s for _, s in adjoint_components(polars)) == sorted(sizes)
        raw_witness(cnf, polys, data, recovered)
        raw += 1
        N = len(data)
        for _ in range(3):
            change = hidden_basis(N, rng)
            matrices = [product_matrix(transpose(change, N), product_matrix(a, change)) for a in polars]
            vectors = [pack(a, N) for a in matrices]
            rows = [unpack(linear(vectors, v), N) for v in hidden_basis(len(vectors), rng)]
            singular_rows += int(all(len(echelon(a)) < N for a in rows))
            assert sorted(s for _, s in adjoint_components(rows)) == sorted(sizes)
            hidden += 1
    for sizes in [(1,1,1), (1,2), (2,2), (2,3), (1,1,2), (3,1,4,2), (1,)*16]:
        fields = [fields_by_size[s] for s in sizes]
        for trial in range(25):
            odd += product_perturbation(fields, rng, trial < 3 and sum(sizes) <= 5)
            witnesses += 1
    return raw, hidden, singular_rows, witnesses, odd


def partial_profiles(rng):
    binary = TwoElements()
    f4, f8, f16 = Field(2), Field(3), Field(4)
    omega16 = next(z for z in range(2,16) if f16.mul(z,z) ^ z == 1)
    profiles = [
        ([binary]*3, [(1,0),(0,1),(1,1)], [1,1,1]),
        ([f4]*2, [(1,2),(2,f4.mul(2,2))], [2]),
        ([f4,f16], [(1,2),(1,omega16)], [2]),
        ([f8], [(3,)], [1]),
        ([f4,f4,binary], [(1,0),(0,1),(1,1)], [1,1,1]),
    ]
    count = without_reference = 0
    for fields, coefficients, expected in profiles:
        n = 2*sum(f.n for f in fields)
        rows = [[0]*n for _ in coefficients[0]]
        offset = 0
        for f, profile in zip(fields, coefficients):
            for i, scalar in enumerate(profile):
                for j, k in product(range(f.n), repeat=2):
                    entry = f.mul(scalar,f.mul(1<<j,1<<k))
                    tr = entry if f.n == 1 else f.trace(entry)
                    if tr:
                        rows[i][offset+j] ^= 1 << (offset+f.n+k)
                        rows[i][offset+f.n+k] ^= 1 << (offset+j)
            offset += 2*f.n
        vectors = [pack(row,n) for row in rows]
        without_reference += int(all(len(echelon(unpack(linear(vectors,w),n))) < n
                                     for w in range(1,1<<len(rows))))
        for _ in range(2):
            change = hidden_basis(n,rng)
            matrices = [product_matrix(transpose(change,n),product_matrix(B,change)) for B in rows]
            assert sorted(s for _,s in adjoint_components(matrices)) == sorted(expected)
            count += 1
    return count, without_reference


def nonreduced_checks():
    nilpotent_pairs = residue_patterns = 0
    for field in [TwoElements(), Field(2), Field(3), Field(4)]:
        q = field.order
        alpha = next(v for v in range(q) if v not in {field.mul(x,x) ^ x for x in range(q)})
        # Local algebra K[epsilon]/epsilon^2, target epsilon, using the constant section.
        for x, y in product(range(q*q), repeat=2):
            a, u = x % q, x // q
            b, v = y % q, y // q
            residue = field.mul(a,b) ^ field.mul(a,a) ^ field.mul(alpha,field.mul(b,b))
            ideal = field.mul(a,v) ^ field.mul(b,u)
            assert residue or ideal != 1
            nilpotent_pairs += 1
    for m in range(1, 7):
        labels = [(a,b) for a,b in product(range(1 << m), repeat=2) if (a & b).bit_count() % 2]
        assert len(labels) == ((1 << m)-1) * (1 << (m-1))
        for a, b in product(range(1 << m), repeat=2):
            if (a & b).bit_count() % 2:
                alpha, beta = labels[labels.index((a,b))]
                row = (b ^ beta) | ((a ^ alpha) << m)
                assert row == 0
            residue_patterns += 1
    return nilpotent_pairs, residue_patterns


def obstruction_checks(rng):
    # All Boolean maps F2^3 -> F2^2 modulo addition of affine functions.
    p = 3
    masks = [m for m in range(1<<p) if m.bit_count() >= 2]
    scalar = [[sum((x&m)==m for i,m in enumerate(masks) if (w>>i)&1)%2 for x in range(1<<p)]
              for w in range(1<<len(masks))]
    slopes = [[((x&a).bit_count()%2) | (((x&b).bit_count()%2)<<1) for x in range(1<<p)]
              for a,b in product(range(1<<p),repeat=2)]
    obstructed = 0
    for first, second in product(scalar,repeat=2):
        word = [u|(v<<1) for u,v in zip(first,second)]
        assert any(len({u^v for u,v in zip(word,slope)}) < 4 for slope in slopes)
        obstructed += 1

    def square_zero_product(x,y):
        a, b = x&1, y&1
        return (a*b) ^ (a*(y&~1)) ^ (b*(x&~1))

    recovered = 0
    for width, copies in [(2,1),(2,2),(3,1),(3,2)]:
        size, n = width*copies, 2*width*copies
        matrices = [[0]*n for _ in range(size)]
        for f in range(copies):
            for i,j in product(range(width), repeat=2):
                for k in bits(square_zero_product(1<<i,1<<j)):
                    a, b = f*width+i, size+f*width+j
                    matrices[f*width+k][a] |= 1 << b
                    matrices[f*width+k][b] |= 1 << a
        basis = hidden_basis(n,rng)
        rows = [product_matrix(transpose(basis,n),product_matrix(B,basis)) for B in matrices]
        assert sorted(s for _,s in adjoint_components(rows,reduced=False)) == [width]*copies
        recovered += 1

    # The nonreduced local enforcing gadget in F2[eps]/(eps^2).
    q = 4
    values = {square_zero_product(x,y) ^ (x&1) ^ (y&1) for x,y in product(range(q),repeat=2)}
    enforce = lambda bit: (2*bit) in values
    patterns = 0
    for a,b,c in product([0,1],repeat=3):
        extend = any(square_zero_product(x,y)==c
                     and all(enforce((x^a)>>k&1) and enforce((y^b)>>k&1) for k in (0,1))
                     for x,y in product(range(q),repeat=2))
        assert extend == (a*b==c)
        patterns += 1
    return obstructed,recovered,patterns


def construct_one_extra_obstruction(word, h):
    q = 1 << h
    prefix = [0]*(2*q)
    rows = []
    previous = Fraction(4, q*q)
    for j in range(1,h+1):
        best = None
        gap = h-j
        for mask in range(2*q):
            labels = [z | (((f >> (j-1) ^ (x&mask).bit_count()) & 1) << (j-1))
                      for x,(z,f) in enumerate(zip(prefix,word))]
            counts = [0]*(1<<j)
            for v in labels:
                counts[v] += 1
            third = sum(n*(n-1)*(n-2) for n in counts)
            second = sum(n*(n-1) for n in counts)
            den = 1 << (j+3*gap)
            value = Fraction(third - 6*(second<<gap) + 16*(len(word)<<(2*gap))-16*den, den)
            if best is None or value < best[0]:
                best = (value, mask, labels)
        value, mask, prefix = best
        assert value <= previous
        previous = value
        rows.append(mask)
    missing = next(v for v in range(q) if v not in prefix)
    assert all(f ^ sum(((x&row).bit_count()%2)<<i for i,row in enumerate(rows)) != missing
               for x,f in enumerate(word))
    return missing


def main():
    rng = Random(9216)
    cnfs = clauses = halved = decoded = 0
    for s in (2, 3, 4):
        field = Field(s)
        for m in (1, 2):
            for compressed in (False, True):
                cnf, n, data = multiplication_cnf(field, m, 1, rng, compressed)
                polys = decode_clauses(cnf)
                recovered, kept = private_projection(polys, n)
                assert set(kept) == data and len(recovered) == s
                assert generated_field([polar(p, len(kept)) for p in recovered]) == s
                raw_witness(cnf, polys, kept, recovered)
                cnfs += 1
                clauses += len(cnf)
    moments = locators = 0
    for s in range(3, 9):
        field = Field(s)
        basis = [1 << j for j in range(s)]
        found, extracted = slope_checks(field, rng)
        moments += found
        locators += extracted
        for _ in range(25):
            channels = [[rng.randrange(field.order) for _ in basis] for _ in range(s.bit_length())]
            half_rows(field, basis, channels, rng.randrange(field.order))
            halved += 1
            h = 2 if s >= 5 else 1
            alpha = rng.randrange(field.order)
            images = rng.sample(range(1, field.order), h)
            error = [linear(images, rng.randrange(1 << h)) for _ in basis]
            values = [c ^ field.mul(alpha, u) for c, u in zip(error, basis)]
            assert decode_scalar(field, basis, values, h) == alpha
            x = avoid_low_rank(field, alpha, error)
            assert len(echelon([c ^ field.mul(x, u) for c, u in zip(values, basis)])) == s
            decoded += 1
    partial, no_reference = partial_profiles(rng)
    obstructed, hard_recoveries, patterns = obstruction_checks(Random(27))
    sampler = Random(72)
    conditional = 0
    for h in range(2,8):
        for _ in range(4):
            word = [sampler.randrange(1<<h) for _ in range(2<<h)]
            construct_one_extra_obstruction(word,h)
            conditional += 1
    print(f"{conditional} conditionally constructed missed affine fibers")
    print(f"{obstructed} affine classes F2^3 -> F2^2 with one-block obstructions, "
          f"{hard_recoveries} hard nonreduced polar centers, {patterns} AND wire patterns")
    print(f"{partial} arbitrary-congruence partial field recoveries; {no_reference} of 5 profiles "
          "have no nonsingular binary linear combination")
    nilpotent_pairs, residue_patterns = nonreduced_checks()
    print(f"{nilpotent_pairs} pairs on four dual-number algebras and {residue_patterns} "
          "square-zero residue assignments exclude their stated targets")
    raw, hidden, singular_rows, witnesses, odd = product_checks(rng)
    print(f"{raw} additional raw product CNFs, {hidden} hidden adjoint-center recoveries "
          f"({singular_rows} with all input rows singular), {witnesses} coupled Schur witnesses, "
          f"{odd} odd fibers")
    print(f"{cnfs} renamed ordinary CNFs ({clauses} clauses), "
          f"{halved} row-halving linear witnesses, {decoded} decoded full-rank perturbations, "
          f"{moments} arbitrary-exponent slope moments and {locators} reconstructed hole lists")


if __name__ == '__main__':
    main()
